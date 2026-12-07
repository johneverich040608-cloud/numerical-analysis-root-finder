/**
 * Numerical Analysis Root-Finding System
 * Bisection, False Position, Brent's, Newton-Raphson, Secant, Fixed Point
 * Professional Implementation with Input Normalization, Extended Math, Edge Case Handling
 */

// ============================================
// EXTENDED MATHEMATICAL FUNCTIONS
// ============================================
const MATH_FUNCS = {
  // Trigonometric
  sin: Math.sin, cos: Math.cos, tan: Math.tan,
  asin: Math.asin, acos: Math.acos, atan: Math.atan,
  atan2: Math.atan2,
  sec: (x) => 1 / Math.cos(x),
  csc: (x) => 1 / Math.sin(x),
  cot: (x) => 1 / Math.tan(x),

  // Hyperbolic
  sinh: Math.sinh, cosh: Math.cosh, tanh: Math.tanh,
  asinh: Math.asinh, acosh: Math.acosh, atanh: Math.atanh,
  sech: (x) => 1 / Math.cosh(x),
  csch: (x) => 1 / Math.sinh(x),
  coth: (x) => 1 / Math.tanh(x),

  // Exponential & Logarithmic
  exp: Math.exp, expm1: Math.expm1,
  log: Math.log, ln: Math.log, log1p: Math.log1p, log10: Math.log10, log2: Math.log2,

  // Power & Root
  sqrt: Math.sqrt, cbrt: Math.cbrt,
  pow: Math.pow, hypot: Math.hypot,

  // Rounding & Sign
  abs: Math.abs, sign: Math.sign,
  floor: Math.floor, ceil: Math.ceil, round: Math.round, trunc: Math.trunc,

  // Min/Max/Clamp
  min: Math.min, max: Math.max,
  clamp: (x, lo, hi) => Math.max(lo, Math.min(hi, x)),

  // Constants
  pi: Math.PI, e: Math.E, ln2: Math.LN2, ln10: Math.LN10,
  sqrt2: Math.SQRT2, sqrt1_2: Math.SQRT1_2,

  // Factorial (using Gamma function approximation for non-integers)
  fact: (function() {
    const g = 7;
    const p = [0.99999999999980993, 676.5203681218851, -1259.1392167224028,
      771.32342877765313, -176.61502916214059, 12.507343278686905,
      -0.13857109526572012, 9.9843695780195716e-6, 1.5056327351493116e-7];
    function gamma(x) {
      if (x < 0.5) return Math.PI / (Math.sin(Math.PI * x) * gamma(1 - x));
      x -= 1;
      let sum = p[0];
      for (let i = 1; i < p.length; i++) sum += p[i] / (x + i);
      const t = x + g + 0.5;
      return Math.sqrt(2 * Math.PI) * Math.pow(t, x + 0.5) * Math.exp(-t) * sum;
    }
    return function fact(n) {
      if (n < 0) return NaN;
      if (n === 0 || n === 1) return 1;
      if (n > 170) return Infinity;
      if (Number.isInteger(n)) {
        let result = 1;
        for (let i = 2; i <= n; i++) result *= i;
        return result;
      }
      return gamma(n + 1);
    };
  })(),

  // Degree/Radian conversion
  deg2rad: (d) => d * Math.PI / 180,
  rad2deg: (r) => r * 180 / Math.PI
};

// ============================================
// INPUT NORMALIZER / PREPROCESSOR
// ============================================
const InputNormalizer = {
  normalize(expr) {
    if (!expr || typeof expr !== 'string') return '';

    let s = expr.trim();

    // 1. Handle equation format: if contains =, convert to (left) - (right)
    if (s.includes('=')) {
      const eqIndex = s.indexOf('=');
      const left = s.substring(0, eqIndex).trim();
      const right = s.substring(eqIndex + 1).trim();
      s = `(${left}) - (${right})`;
    }

    // 2. Unicode normalization
    s = s.normalize('NFKC');

    // 3. Replace common unicode math symbols
    s = s
      .replace(/×/g, '*')
      .replace(/÷/g, '/')
      .replace(/−/g, '-')
      .replace(/∙/g, '*')
      .replace(/·/g, '*')
      .replace(/√/g, 'sqrt')
      .replace(/∛/g, 'cbrt')
      .replace(/∞/g, 'Infinity')
      .replace(/π|Π/g, 'pi')
      .replace(/ℯ|ⅇ/g, 'e')
      .replace(/²/g, '^2')
      .replace(/³/g, '^3')
      .replace(/¹/g, '^1');

    // 4. Handle implicit multiplication
    s = this.insertImplicitMultiplication(s);

    // 5. Normalize exponentiation
    s = s.replace(/\*\*/g, '^');

    // 6. Handle factorial notation
    s = s.replace(/(\d+|[a-zA-Z_][a-zA-Z0-9_]*|\))\s*!/g, 'fact($1)');

    // 7. Handle percentage
    s = s.replace(/(\d+(?:\.\d+)?)\s*%/g, '($1/100)');

    // 8. Normalize scientific notation
    s = s.replace(/([0-9])([eE][+-]?[0-9])/g, '$1*$2');

    // 9. Remove extra whitespace
    s = s.replace(/\s+/g, ' ').trim();

    // 10. Handle leading/trailing operators
    s = s.replace(/^\+/, '').replace(/\+$/, '');

    return s;
  },

  insertImplicitMultiplication(s) {
    const funcNames = '(sin|cos|tan|asin|acos|atan|atan2|sec|csc|cot|sinh|cosh|tanh|asinh|acosh|atanh|sech|csch|coth|exp|expm1|log|ln|log1p|log10|log2|sqrt|cbrt|abs|sign|floor|ceil|round|trunc|min|max|clamp|deg2rad|rad2deg|fact)';
    const varNames = '(x|y|z|t|pi|e|π|ℯ)';

    let protected = s.replace(new RegExp(`(${funcNames})\\s*\\(`, 'g'), '$1§(');
    protected = protected.replace(new RegExp(`\\b(${varNames})\\b`, 'g'), '§$1§');

    protected = protected
      .replace(/([0-9])\s*(\()/g, '$1*(')
      .replace(/([0-9])\s*([a-zA-Z_πℯ√])/g, '$1*$2')
      .replace(new RegExp(`(§${varNames}§)\\s*(\\()`, 'g'), '$1*(')
      .replace(new RegExp(`(§${varNames}§)\\s*([0-9])`, 'g'), '$1*$2')
      .replace(/\)\s*(\()/g, ')*(')
      .replace(/\)\s*([a-zA-Z_πℯ√0-9])/g, ')*$1');

    return protected
      .replace(/§\(/g, '(')
      .replace(/§/g, '');
  },

  validate(expr) {
    const errors = [];
    const warnings = [];

    if (!expr || !expr.trim()) {
      errors.push('Expression is empty');
      return { valid: false, errors, warnings };
    }

    let parenDepth = 0;
    for (let i = 0; i < expr.length; i++) {
      if (expr[i] === '(') parenDepth++;
      else if (expr[i] === ')') parenDepth--;
      if (parenDepth < 0) {
        errors.push(`Unmatched closing parenthesis at position ${i}`);
        break;
      }
    }
    if (parenDepth > 0) errors.push(`${parenDepth} unmatched opening parenthesis`);

    const invalidChars = expr.match(/[^0-9a-zA-Z_\s\+\-\*\/\^\(\)\.\,\%\!\=\<\>]/g);
    if (invalidChars) {
      const unique = [...new Set(invalidChars)];
      warnings.push(`Unusual characters found: ${unique.join(', ')}`);
    }

    if (/\/s*0(\s*[^0-9])/g.test(expr)) {
      warnings.push('Possible division by zero detected');
    }

    if (/\(\s*\)/.test(expr)) {
      errors.push('Empty parentheses found');
    }

    if (/[\+\-\*\/]{2,}/.test(expr.replace(/\*\*/g, ''))) {
      warnings.push('Consecutive operators may cause parsing errors');
    }

    return { valid: errors.length === 0, errors, warnings };
  },

  preprocess(expr) {
    const normalized = this.normalize(expr);
    const validation = this.validate(normalized);
    return { normalized, ...validation };
  }
};

// ============================================
// SAFE EXPRESSION PARSER (Recursive Descent)
// ============================================
function tokenize(expr) {
  const tokens = [];
  let i = 0;
  while (i < expr.length) {
    const ch = expr[i];
    if (/\s/.test(ch)) { i++; continue; }
    if (/[0-9.]/.test(ch)) {
      let num = '';
      let hasDot = false;
      while (i < expr.length && /[0-9.]/.test(expr[i])) {
        if (expr[i] === '.') {
          if (hasDot) break;
          hasDot = true;
        }
        num += expr[i++];
      }
      const val = parseFloat(num);
      if (isNaN(val)) throw new Error(`Invalid number: ${num}`);
      tokens.push({ type: 'number', value: val });
    } else if (/[a-zA-Z_πℯ]/.test(ch)) {
      let ident = '';
      while (i < expr.length && /[a-zA-Z0-9_πℯ]/.test(expr[i])) ident += expr[i++];
      tokens.push({ type: 'ident', value: ident });
    } else if (ch === '^' || (ch === '*' && expr[i+1] === '*')) {
      if (ch === '*' && expr[i+1] === '*') { tokens.push({ type: 'op', value: '^' }); i += 2; }
      else { tokens.push({ type: 'op', value: '^' }); i++; }
    } else if ('+-*/(),'.includes(ch)) {
      tokens.push({ type: 'op', value: ch });
      i++;
    } else {
      throw new Error(`Invalid character: '${ch}' at position ${i}`);
    }
  }
  return tokens;
}

function parse(tokens) {
  let pos = 0;
  const peek = () => tokens[pos];
  const consume = (type, value) => {
    const t = peek();
    if (!t || t.type !== type || (value && t.value !== value)) {
      throw new Error(`Expected ${type}${value ? ' ' + value : ''}, got ${t?.type} ${t?.value ?? 'EOF'} at position ${pos}`);
    }
    pos++;
    return t;
  };

  const parsePrimary = () => {
    const t = peek();
    if (!t) throw new Error('Unexpected end of expression');
    if (t.type === 'number') { consume('number'); return { type: 'num', value: t.value }; }
    if (t.type === 'ident') {
      const name = t.value;
      consume('ident');
      if (peek()?.value === '(') {
        consume('op', '(');
        const args = [];
        if (peek()?.value !== ')') {
          args.push(parseExpression());
          while (peek()?.value === ',') {
            consume('op', ',');
            args.push(parseExpression());
          }
        }
        consume('op', ')');
        return { type: 'call', name, args };
      }
      if (name in MATH_FUNCS && typeof MATH_FUNCS[name] === 'number') {
        return { type: 'const', value: MATH_FUNCS[name] };
      }
      if (name === 'x') return { type: 'var' };
      throw new Error(`Unknown identifier: ${name}`);
    }
    if (t.value === '(') {
      consume('op', '(');
      const node = parseExpression();
      consume('op', ')');
      return node;
    }
    if (t.value === '-') { consume('op', '-'); return { type: 'neg', expr: parsePrimary() }; }
    if (t.value === '+') { consume('op', '+'); return parsePrimary(); }
    throw new Error(`Unexpected token: ${t.value}`);
  };

  const parsePower = () => {
    let left = parsePrimary();
    while (peek()?.value === '^') {
      consume('op', '^');
      left = { type: 'pow', left, right: parsePrimary() };
    }
    return left;
  };

  const parseTerm = () => {
    let left = parsePower();
    while (['*', '/'].includes(peek()?.value)) {
      const op = consume('op').value;
      left = { type: 'binop', op, left, right: parsePower() };
    }
    return left;
  };

  const parseExpression = () => {
    let left = parseTerm();
    while (['+', '-'].includes(peek()?.value)) {
      const op = consume('op').value;
      left = { type: 'binop', op, left, right: parseTerm() };
    }
    return left;
  };

  const ast = parseExpression();
  if (pos < tokens.length) throw new Error(`Unexpected tokens after expression at position ${pos}`);
  return ast;
}

function evaluate(ast, x) {
  switch (ast.type) {
    case 'num': return ast.value;
    case 'const': return ast.value;
    case 'var': return x;
    case 'neg': return -evaluate(ast.expr, x);
    case 'call': {
      const fn = MATH_FUNCS[ast.name];
      if (!fn) throw new Error(`Unknown function: ${ast.name}`);
      const argVals = ast.args.map(a => evaluate(a, x));
      return fn(...argVals);
    }
    case 'binop': {
      const a = evaluate(ast.left, x);
      const b = evaluate(ast.right, x);
      switch (ast.op) {
        case '+': return a + b;
        case '-': return a - b;
        case '*': return a * b;
        case '/': return b === 0 ? NaN : a / b;
        case '^': return Math.pow(a, b);
      }
    }
    case 'pow': return Math.pow(evaluate(ast.left, x), evaluate(ast.right, x));
  }
  throw new Error(`Unknown AST node: ${ast.type}`);
}

function buildEvaluator(exprStr) {
  const { normalized, valid, errors, warnings } = InputNormalizer.preprocess(exprStr);
  if (!valid) throw new Error(errors.join('; '));
  if (warnings.length) console.warn('[InputNormalizer] Warnings:', warnings.join('; '));
  const tokens = tokenize(normalized);
  const ast = parse(tokens);
  return (x) => evaluate(ast, x);
}

// ============================================
// EDGE CASE DETECTION & HANDLING
// ============================================
const EdgeCaseAnalyzer = {
  analyze(fn, a, b, samples = 50) {
    const issues = [];
    let prevY = null;
    let signChanges = 0;
    let prevSign = 0;
    let finiteCount = 0;
    let nanCount = 0;
    let infCount = 0;
    let extremaCount = 0;
    let prevSlope = 0;

    for (let i = 0; i <= samples; i++) {
      const x = a + (b - a) * i / samples;
      const y = fn(x);

      if (!isFinite(y)) {
        if (isNaN(y)) nanCount++;
        else infCount++;
        continue;
      }
      finiteCount++;

      const sign = y > 0 ? 1 : (y < 0 ? -1 : 0);
      if (prevSign !== 0 && sign !== 0 && sign !== prevSign) signChanges++;
      if (sign !== 0) prevSign = sign;

      if (prevY !== null) {
        const slope = y - prevY;
        if (prevSlope !== 0 && slope !== 0 && Math.sign(slope) !== Math.sign(prevSlope)) {
          extremaCount++;
        }
        prevSlope = slope;
      }
      prevY = y;
    }

    if (finiteCount < samples * 0.3) issues.push({ type: 'mostly_nonfinite', severity: 'error', message: 'Function is non-finite over most of the interval' });
    if (nanCount > 0) issues.push({ type: 'nan_values', severity: 'warning', message: `${nanCount} NaN values detected` });
    if (infCount > 0) issues.push({ type: 'infinite_values', severity: 'warning', message: `${infCount} infinite values detected` });
    if (signChanges === 0 && finiteCount > 0) issues.push({ type: 'no_sign_change', severity: 'error', message: 'No sign change detected in interval (bisection requires sign change)' });
    if (signChanges > 1) issues.push({ type: 'multiple_roots', severity: 'info', message: `${signChanges} sign changes detected — multiple roots possible` });
    if (extremaCount > 5) issues.push({ type: 'highly_oscillatory', severity: 'warning', message: 'Function appears highly oscillatory — convergence may be slow' });

    return { issues, signChanges, finiteCount, extremaCount };
  },

  analyzeDerivative(fn, x0, h = 1e-6) {
    const issues = [];
    const fx = fn(x0);
    const dfx = (fn(x0 + h) - fn(x0 - h)) / (2 * h);

    if (!isFinite(fx)) issues.push({ type: 'nonfinite_at_guess', severity: 'error', message: 'Function is non-finite at initial guess' });
    if (!isFinite(dfx)) issues.push({ type: 'nonfinite_derivative', severity: 'error', message: 'Derivative is non-finite at initial guess' });
    if (Math.abs(dfx) < 1e-12) issues.push({ type: 'near_zero_derivative', severity: 'error', message: 'Derivative near zero — Newton will diverge' });
    if (Math.abs(dfx) < 1e-6) issues.push({ type: 'small_derivative', severity: 'warning', message: 'Very small derivative — slow convergence expected' });
    if (Math.abs(fx / dfx) > 1e6) issues.push({ type: 'large_step', severity: 'warning', message: 'First Newton step would be very large — possible divergence' });

    return { issues, fx, dfx, firstStep: fx / dfx };
  },

  detectOscillation(history, window = 5) {
    if (history.length < window) return false;
    const recent = history.slice(-window);
    let directionChanges = 0;
    for (let i = 1; i < recent.length; i++) {
      if ((recent[i] - recent[i-1]) * (recent[i-1] - recent[i-2]) < 0) directionChanges++;
    }
    return directionChanges >= window - 2;
  },

  detectDivergence(history, threshold = 1e10) {
    if (history.length < 2) return false;
    const last = history[history.length - 1];
    const prev = history[history.length - 2];
    return Math.abs(last) > threshold || Math.abs(last - prev) > threshold;
  }
};

// ============================================
// NUMERICAL METHODS
// ============================================
function numericalDerivative(fn, x) {
  const h = Math.max(1e-6, Math.abs(x) * 1e-4);
  const fp = fn(x + h);
  const fm = fn(x - h);
  if (!isFinite(fp) || !isFinite(fm)) return NaN;
  return (fp - fm) / (2 * h);
}

function bisection(fn, a, b, tol, maxIter) {
  const fa = fn(a), fb = fn(b);
  if (!isFinite(fa) || !isFinite(fb)) throw new Error('Function evaluates to non-finite at bounds');
  if (fa * fb >= 0) throw new Error('No sign change: f(a) and f(b) must have opposite signs');
  if (a >= b) throw new Error('Lower bound must be less than upper bound');

  const rows = [];
  let cPrev = a;
  const history = [];

  for (let i = 1; i <= maxIter; i++) {
    const c = (a + b) / 2;
    const fc = fn(c);
    const intervalWidth = b - a;
    const error = i === 1 ? intervalWidth / 2 : Math.abs(c - cPrev);

    const converged = (Math.abs(fc) < 1e-15 || error <= tol);
    rows.push({ iter: i, a, b, c, fc, error, intervalWidth, converged });
    history.push(c);

    if (i > 5 && EdgeCaseAnalyzer.detectOscillation(history)) {
      console.warn('[Bisection] Oscillation detected');
    }

    if (converged) return { rows, root: c, iterations: i, converged: true, history };

    if (fn(a) * fc < 0) b = c;
    else a = c;
    cPrev = c;
  }
  return { rows, root: (a + b) / 2, iterations: maxIter, converged: false, history };
}

function falsePosition(fn, a, b, tol, maxIter) {
  const fa = fn(a), fb = fn(b);
  if (!isFinite(fa) || !isFinite(fb)) throw new Error('Non-finite at bounds');
  if (fa * fb >= 0) throw new Error('No sign change: f(a) and f(b) must have opposite signs');
  if (a >= b) throw new Error('Lower bound must be less than upper bound');

  const rows = [];
  let aCurr = a, bCurr = b, faCurr = fa, fbCurr = fb;
  let cPrev = a;

  for (let i = 1; i <= maxIter; i++) {
    const c = (aCurr * fbCurr - bCurr * faCurr) / (fbCurr - faCurr);
    const fc = fn(c);
    if (!isFinite(fc)) throw new Error('Non-finite function value');

    const intervalWidth = bCurr - aCurr;
    const error = i === 1 ? intervalWidth / 2 : Math.abs(c - cPrev);

    const converged = (Math.abs(fc) < 1e-15 || error <= tol);
    rows.push({ iter: i, a: aCurr, b: bCurr, c, fc, error, intervalWidth, converged });

    if (converged) return { rows, root: c, iterations: i, converged: true, history: rows.map(r => r.c) };

    if (faCurr * fc < 0) {
      bCurr = c;
      fbCurr = fc;
    } else {
      aCurr = c;
      faCurr = fc;
    }
    cPrev = c;
  }
  const cFinal = (aCurr * fbCurr - bCurr * faCurr) / (fbCurr - faCurr);
  return { rows, root: cFinal, iterations: maxIter, converged: false, history: rows.map(r => r.c) };
}

function brentMethod(fn, a, b, tol, maxIter) {
  const fa = fn(a), fb = fn(b);
  if (!isFinite(fa) || !isFinite(fb)) throw new Error('Non-finite at bounds');
  if (fa * fb >= 0) throw new Error('No sign change');

  const rows = [];
  let aCurr = a, bCurr = b, faCurr = fa, fbCurr = fb;
  let cCurr = a, fcCurr = fa;
  let d = b - a, e = d;
  let mflag = true;
  let prevRoot = a;

  for (let i = 1; i <= maxIter; i++) {
    if (Math.abs(faCurr) < Math.abs(fbCurr)) {
      [aCurr, bCurr] = [bCurr, aCurr];
      [faCurr, fbCurr] = [fbCurr, faCurr];
    }

    const tolAct = 2 * Number.EPSILON * Math.abs(bCurr) + tol / 2;
    const m = 0.5 * (aCurr - bCurr);

    if (Math.abs(m) <= tolAct || fbCurr === 0) {
      rows.push({ iter: i, a: aCurr, b: bCurr, c: bCurr, fc: fbCurr, error: Math.abs(m), converged: true });
      return { rows, root: bCurr, iterations: i, converged: true, history: rows.map(r => r.c) };
    }

    let p = 0, q = 0;
    if (Math.abs(e) < tolAct || Math.abs(faCurr) <= Math.abs(fbCurr)) {
      d = m;
      e = d;
      mflag = true;
    } else {
      const s = fbCurr / faCurr;
      if (aCurr === cCurr) {
        p = 2 * m * s;
        q = 1 - s;
      } else {
        const q_i = faCurr / fcCurr;
        const r = fbCurr / fcCurr;
        p = s * (2 * m * q_i * (q_i - r) - (bCurr - aCurr) * (r - 1));
        q = (q_i - 1) * (r - 1) * (s - 1);
      }

      if (p > 0) q = -q;
      else p = -p;

      const cond1 = 2 * p < 3 * m * q - Math.abs(tolAct * q);
      const cond2 = p < Math.abs(0.5 * e * q);

      if (cond1 && cond2) {
        e = d;
        d = p / q;
        mflag = false;
      } else {
        d = m;
        e = d;
        mflag = true;
      }
    }

    cCurr = bCurr;
    fcCurr = fbCurr;
    prevRoot = bCurr;

    if (Math.abs(d) > tolAct) {
      bCurr += (d > 0 ? 1 : -1) * Math.abs(d);
    } else {
      bCurr += (m > 0 ? 1 : -1) * tolAct;
    }
    fbCurr = fn(bCurr);
    if (!isFinite(fbCurr)) throw new Error('Non-finite function value');

    const error = Math.abs(bCurr - prevRoot);
    const converged = (Math.abs(fbCurr) < 1e-15 || error <= tol);
    rows.push({ iter: i, a: aCurr, b: bCurr, c: bCurr, fc: fbCurr, error, converged });

    if (converged) return { rows, root: bCurr, iterations: i, converged: true, history: rows.map(r => r.c) };
  }
  return { rows, root: bCurr, iterations: maxIter, converged: false, history: rows.map(r => r.c) };
}

function newtonRaphson(fn, x0, tol, maxIter) {
  const rows = [];
  let x = x0;
  const history = [];

  const derivCheck = EdgeCaseAnalyzer.analyzeDerivative(fn, x0);
  derivCheck.issues.forEach(iss => console.warn('[Newton] ' + iss.message));

  for (let i = 1; i <= maxIter; i++) {
    const fx = fn(x);
    const dfx = numericalDerivative(fn, x);
    if (!isFinite(fx) || !isFinite(dfx)) throw new Error('Non-finite function/derivative value');
    if (Math.abs(dfx) < 1e-14) throw new Error('Derivative near zero; cannot continue');

    const step = fx / dfx;
    const xNext = x - step;
    const error = Math.abs(xNext - x);

    const converged = (Math.abs(fx) < 1e-15 || error <= tol);
    rows.push({ iter: i, x, fx, dfx, error, step, converged });
    history.push(xNext);

    if (i > 3) {
      if (EdgeCaseAnalyzer.detectOscillation(history)) {
        console.warn('[Newton] Oscillation detected — may not converge');
      }
      if (EdgeCaseAnalyzer.detectDivergence(history)) {
        console.warn('[Newton] Divergence detected');
      }
    }

    if (converged) return { rows, root: xNext, iterations: i, converged: true, history };
    x = xNext;
  }
  return { rows, root: x, iterations: maxIter, converged: false, history };
}

function secant(fn, x0, x1, tol, maxIter) {
  const rows = [];
  let xPrev = x0;
  let xCurr = x1;
  const history = [x0, x1];

  for (let i = 1; i <= maxIter; i++) {
    const fPrev = fn(xPrev);
    const fCurr = fn(xCurr);
    if (!isFinite(fPrev) || !isFinite(fCurr)) throw new Error('Non-finite function value');

    if (Math.abs(fCurr - fPrev) < 1e-14) throw new Error('Secant denominator near zero');

    const xNext = xCurr - fCurr * (xCurr - xPrev) / (fCurr - fPrev);
    const error = Math.abs(xNext - xCurr);

    const converged = (Math.abs(fCurr) < 1e-15 || error <= tol);
    rows.push({ iter: i, xPrev, xCurr, fPrev, fCurr, xNext, error, converged });
    history.push(xNext);

    if (converged) return { rows, root: xNext, iterations: i, converged: true, history };

    xPrev = xCurr;
    xCurr = xNext;
  }
  return { rows, root: xCurr, iterations: maxIter, converged: false, history };
}

function fixedPointIteration(g, x0, tol, maxIter) {
  const rows = [];
  let x = x0;
  const history = [x];

  for (let i = 1; i <= maxIter; i++) {
    const xNext = g(x);
    if (!isFinite(xNext)) throw new Error('Non-finite g(x) value');

    const error = Math.abs(xNext - x);
    const converged = (error <= tol);
    rows.push({ iter: i, x, gx: xNext, error, converged });
    history.push(xNext);

    if (converged) return { rows, root: xNext, iterations: i, converged: true, history };
    x = xNext;
  }
  return { rows, root: x, iterations: maxIter, converged: false, history };
}

// ============================================
// COMPLEX NUMBER HELPER (for convergence analysis only)
// ============================================
const Complex = {
  add: (a, b) => ({ re: a.re + b.re, im: a.im + b.im }),
  sub: (a, b) => ({ re: a.re - b.re, im: a.im - b.im }),
  mul: (a, b) => ({ re: a.re * b.re - a.im * b.im, im: a.re * b.im + a.im * b.re }),
  div: (a, b) => {
    const denom = b.re * b.re + b.im * b.im;
    return { re: (a.re * b.re + a.im * b.im) / denom, im: (a.im * b.re - a.re * b.im) / denom };
  },
  sqrt: (z) => {
    const r = Math.sqrt(z.re * z.re + z.im * z.im);
    const theta = Math.atan2(z.im, z.re) / 2;
    return { re: Math.sqrt(r) * Math.cos(theta), im: Math.sqrt(r) * Math.sin(theta) };
  },
  abs: (z) => Math.sqrt(z.re * z.re + z.im * z.im),
  fromReal: (x) => ({ re: x, im: 0 }),
  toString: (z, prec = 6) => {
    if (Math.abs(z.im) < 1e-10) return z.re.toFixed(prec);
    return `${z.re.toFixed(prec)}${z.im >= 0 ? '+' : ''}${z.im.toFixed(prec)}i`;
  }
};

// ============================================
// UI STATE & HELPERS
// ============================================
const els = {
  method: document.getElementById('method'),
  fx: document.getElementById('fx'),
  fxHint: document.getElementById('fxHint'),
  valA: document.getElementById('valA'),
  valB: document.getElementById('valB'),
  labelA: document.getElementById('labelA'),
  labelB: document.getElementById('labelB'),
  fieldB: document.getElementById('fieldB'),
  tol: document.getElementById('tol'),
  maxIter: document.getElementById('maxIter'),
  form: document.getElementById('solverForm'),
  clearBtn: document.getElementById('clearBtn'),
  plotBtn: document.getElementById('plotBtn'),
  compareBtn: document.getElementById('compareBtn'),
  exportCsvBtn: document.getElementById('exportCsvBtn'),
  scanRootsBtn: document.getElementById('scanRootsBtn'),
  zoomToRoot: document.getElementById('zoomToRoot'),
  statusBox: document.getElementById('statusBox'),
  plotMin: document.getElementById('plotMin'),
  plotMax: document.getElementById('plotMax'),
  canvas: document.getElementById('graphCanvas'),
  tableHead: document.getElementById('tableHead'),
  tableBody: document.getElementById('tableBody'),
  tableEmpty: document.getElementById('tableEmpty'),
  presetBtns: document.querySelectorAll('.preset-btn'),
  keypadBtns: document.querySelectorAll('.keypad-btn')
};

let graphFn = null;
let lastRoot = null;
let lastMethod = null;
let lastBracket = null;
let lastNewtonHistory = null;

function fmt(val, prec = 6) {
  if (!isFinite(val)) return val === Infinity ? '∞' : val === -Infinity ? '-∞' : 'NaN';
  if (Math.abs(val) < 1e-12) return '0.' + '0'.repeat(prec);
  if (Math.abs(val) >= 1e6 || (Math.abs(val) < 1e-4 && val !== 0)) {
    return val.toExponential(prec);
  }
  return val.toFixed(prec);
}

function setStatus(text, type = '') {
  const box = els.statusBox;
  box.className = 'status' + (type ? ' status--' + type : '');
  box.innerHTML = `<span class="status__icon" aria-hidden="true"></span><span class="status__text">${text}</span>`;
}

function clearOutput() {
  els.tableHead.innerHTML = '';
  els.tableBody.innerHTML = '';
  els.tableEmpty.hidden = false;
  setStatus('Ready. Configure parameters and click <strong>Solve Root</strong>.');
  clearGraph();
  els.fxHint.textContent = '';
  els.fxHint.className = 'form__hint';
  els.fx.style.borderColor = '';
  els.valA.style.borderColor = '';
  els.valB.style.borderColor = '';
  lastRoot = null;
  lastMethod = null;
  lastBracket = null;
  lastNewtonHistory = null;
}

function renderTable(headers, rows, convergedIdx = -1) {
  els.tableEmpty.hidden = true;
  els.tableHead.innerHTML = '<tr>' + headers.map(h => `<th>${h}</th>`).join('') + '</tr>';
  els.tableBody.innerHTML = rows.map((r, i) =>
    '<tr' + (i === convergedIdx ? ' class="converged"' : '') + '>' +
    r.map(cell => `<td>${cell}</td>`).join('') +
    '</tr>'
  ).join('');
}

// ============================================
// GRAPHING
// ============================================
function resizeCanvas() {
  const rect = els.canvas.getBoundingClientRect();
  const dpr = window.devicePixelRatio || 1;
  els.canvas.width = rect.width * dpr;
  els.canvas.height = rect.height * dpr;
  const ctx = els.canvas.getContext('2d');
  ctx.scale(dpr, dpr);
}

function clearGraph() {
  resizeCanvas();
  const ctx = els.canvas.getContext('2d');
  ctx.clearRect(0, 0, els.canvas.width, els.canvas.height);
}

function plotFunction(root = null, bracket = null, newtonHistory = null) {
  const exprStr = els.fx.value.trim();
  try { graphFn = buildEvaluator(exprStr); } catch { return; }

  const xMin = parseFloat(els.plotMin.value) || -3;
  const xMax = parseFloat(els.plotMax.value) || 3;
  if (xMin >= xMax) return;

  let useXMin = xMin, useXMax = xMax;
  if (els.zoomToRoot.checked && root !== null && isFinite(root)) {
    const tol = parseFloat(els.tol.value) || 1e-4;
    const rootMag = Math.abs(root);
    const span = Math.max(tol * 100, rootMag * 0.01, 1e-6);
    const maxSpan = (xMax - xMin) * 0.5;
    const clampedSpan = Math.min(span, maxSpan);
    useXMin = root - clampedSpan;
    useXMax = root + clampedSpan;
  }

  resizeCanvas();
  const ctx = els.canvas.getContext('2d');
  const width = els.canvas.clientWidth;
  const height = els.canvas.clientHeight;
  const pad = 48;

  let yMin = Infinity, yMax = -Infinity;
  const SAMPLES = 800;
  for (let i = 0; i <= SAMPLES; i++) {
    const x = useXMin + (useXMax - useXMin) * i / SAMPLES;
    const y = graphFn(x);
    if (isFinite(y) && Math.abs(y) < 1e10) {
      yMin = Math.min(yMin, y);
      yMax = Math.max(yMax, y);
    }
  }
  if (!isFinite(yMin)) { yMin = -1; yMax = 1; }
  const yRange = yMax - yMin || 1;
  yMin -= yRange * 0.12; yMax += yRange * 0.12;

  const xScale = (width - 2 * pad) / (useXMax - useXMin);
  const yScale = (height - 2 * pad) / (yMax - yMin);
  const mapX = (x) => pad + (x - useXMin) * xScale;
  const mapY = (y) => height - pad - (y - yMin) * yScale;

  ctx.strokeStyle = '#1e293b';
  ctx.lineWidth = 1;
  ctx.beginPath();
  for (let i = 1; i < 10; i++) {
    const x = pad + (width - 2*pad) * i / 10;
    ctx.moveTo(x, pad); ctx.lineTo(x, height - pad);
  }
  for (let i = 1; i < 10; i++) {
    const y = pad + (height - 2*pad) * i / 10;
    ctx.moveTo(pad, y); ctx.lineTo(width - pad, y);
  }
  ctx.stroke();

  ctx.strokeStyle = '#334155';
  ctx.lineWidth = 1.2;
  ctx.beginPath();
  ctx.moveTo(pad, mapY(0)); ctx.lineTo(width - pad, mapY(0));
  ctx.moveTo(mapX(0), pad); ctx.lineTo(mapX(0), height - pad);
  ctx.stroke();

  if (bracket && bracket.a !== undefined && bracket.b !== undefined) {
    const a = Math.max(bracket.a, useXMin);
    const b = Math.min(bracket.b, useXMax);
    if (a < b) {
      ctx.fillStyle = 'rgba(0, 212, 212, 0.08)';
      ctx.fillRect(mapX(a), pad, mapX(b) - mapX(a), height - 2*pad);
      ctx.strokeStyle = 'rgba(0, 212, 212, 0.4)';
      ctx.lineWidth = 1;
      ctx.setLineDash([6, 4]);
      ctx.beginPath();
      ctx.moveTo(mapX(a), pad); ctx.lineTo(mapX(a), height - pad);
      ctx.moveTo(mapX(b), pad); ctx.lineTo(mapX(b), height - pad);
      ctx.stroke();
      ctx.setLineDash([]);
      ctx.fillStyle = '#00d4d4';
      ctx.font = '10px var(--font-mono)';
      ctx.textAlign = 'center';
      ctx.fillText('a', mapX(a), pad - 6);
      ctx.fillText('b', mapX(b), pad - 6);
    }
  }

  if (newtonHistory && newtonHistory.length > 1) {
    ctx.strokeStyle = 'rgba(251, 191, 36, 0.5)';
    ctx.lineWidth = 1;
    ctx.setLineDash([4, 4]);
    ctx.lineCap = 'round';

    for (let i = 0; i < newtonHistory.length - 1; i++) {
      const x0 = newtonHistory[i];
      const x1 = newtonHistory[i + 1];
      const fx0 = graphFn(x0);
      const fx1 = graphFn(x1);
      if (!isFinite(fx0) || !isFinite(fx1)) continue;

      const px0 = mapX(x0), py0 = mapY(fx0);
      const px1 = mapX(x1), py1 = mapY(0);

      ctx.beginPath();
      ctx.moveTo(px0, py0);
      ctx.lineTo(px1, py1);
      ctx.stroke();

      ctx.beginPath();
      ctx.moveTo(px0, py0);
      ctx.lineTo(px0, mapY(0));
      ctx.stroke();

      ctx.fillStyle = 'rgba(251, 191, 36, 0.7)';
      ctx.beginPath();
      ctx.arc(px0, mapY(0), 3, 0, Math.PI * 2);
      ctx.fill();
    }
    ctx.setLineDash([]);
  }

  ctx.strokeStyle = '#00d4d4';
  ctx.lineWidth = 2.2;
  ctx.lineCap = 'round';
  ctx.lineJoin = 'round';

  let started = false;
  for (let i = 0; i <= 800; i++) {
    const x = useXMin + (useXMax - useXMin) * i / 800;
    const y = graphFn(x);
    if (isFinite(y) && Math.abs(y) < 1e10) {
      const px = mapX(x), py = mapY(y);
      if (!started) { ctx.beginPath(); ctx.moveTo(px, py); started = true; }
      else { ctx.lineTo(px, py); }
    } else {
      if (started) { ctx.stroke(); started = false; }
    }
  }
  if (started) ctx.stroke();

  if (root !== null && isFinite(root) && root >= useXMin && root <= useXMax) {
    const yRoot = graphFn(root);
    if (isFinite(yRoot)) {
      const px = mapX(root), py = mapY(yRoot);
      const grad = ctx.createRadialGradient(px, py, 0, px, py, 16);
      grad.addColorStop(0, 'rgba(0, 212, 212, 0.35)');
      grad.addColorStop(1, 'rgba(0, 212, 212, 0)');
      ctx.fillStyle = grad;
      ctx.beginPath(); ctx.arc(px, py, 16, 0, Math.PI * 2); ctx.fill();
      ctx.fillStyle = '#10d97a';
      ctx.beginPath(); ctx.arc(px, py, 6, 0, Math.PI * 2); ctx.fill();
      ctx.strokeStyle = '#fff';
      ctx.lineWidth = 2;
      ctx.stroke();
      const label = `Root ≈ ${fmt(root)}`;
      ctx.fillStyle = '#00d4d4';
      ctx.font = '11px var(--font-mono)';
      const labelWidth = ctx.measureText(label).width;
      let labelX = px + 10;
      let labelY = py - 10;
      if (labelX + labelWidth > width - pad - 5) {
        labelX = px - labelWidth - 10;
        ctx.textAlign = 'right';
      } else {
        ctx.textAlign = 'left';
      }
      if (labelY < pad + 15) labelY = py + 20;
      ctx.fillText(label, labelX, labelY);
    }
  }

  ctx.fillStyle = '#6a82a0';
  ctx.font = '11px var(--font-ui)';
  ctx.textAlign = 'right';
  ctx.fillText('f(x)', width - 12, 22);
  ctx.textAlign = 'center';
  ctx.fillText('x', width - 18, height - 12);
}

window.addEventListener('resize', () => { if (graphFn) plotFunction(lastRoot, lastBracket, lastNewtonHistory); });

// ============================================
// PRESETS
// ============================================
const PRESETS = {
  bisection:  { method: 'bisection', fx: 'x^3 - x - 2',       a: 1,   b: 2,   tol: 0.0001, maxIter: 50 },
  newton:     { method: 'newton',    fx: 'x^3 - x - 2',       a: 1.5, b: 1.7, tol: 0.0001, maxIter: 50 },
  trig:       { method: 'bisection', fx: 'cos(x) - x',        a: 0,   b: 1,   tol: 0.0001, maxIter: 50 },
  poly:       { method: 'newton',    fx: 'x^5 - 3*x + 1',     a: 1,   b: 1.2, tol: 0.0001, maxIter: 50 },
  hyperbolic: { method: 'newton',    fx: 'sinh(x) - 2',       a: 1,   b: 1.5, tol: 0.0001, maxIter: 50 },
  logexp:     { method: 'bisection', fx: 'log(x) - exp(-x)',  a: 0.5, b: 2,   tol: 0.0001, maxIter: 50 },
  multiroot:  { method: 'bisection', fx: 'sin(x) - x/2',      a: -3,  b: 3,   tol: 0.0001, maxIter: 50 },
  secant1:    { method: 'secant',    fx: 'x^3 - x - 2',       a: 1,   b: 2,   tol: 0.0001, maxIter: 50 },
  secant2:    { method: 'secant',    fx: 'cos(x) - x',        a: 0.5, b: 1,   tol: 0.0001, maxIter: 50 },
  falsepos:   { method: 'falsepos',  fx: 'x^3 - x - 2',       a: 1,   b: 2,   tol: 0.0001, maxIter: 50 },
  brent:      { method: 'brent',     fx: 'x^3 - x - 2',       a: 1,   b: 2,   tol: 0.0001, maxIter: 50 },
  fixedpoint: { method: 'fixedpoint', fx: 'cos(x)',            a: 0.5, b: 0.7, tol: 0.0001, maxIter: 50 }
};

function applyPreset(key) {
  const p = PRESETS[key];
  els.method.value = p.method;
  els.fx.value = p.fx;
  els.valA.value = p.a;
  if (p.b !== undefined) els.valB.value = p.b;
  els.tol.value = p.tol;
  els.maxIter.value = p.maxIter;
  toggleMethodFields();
  if (p.a !== undefined && p.b !== undefined) {
    const a = parseFloat(p.a);
    const b = parseFloat(p.b);
    if (!isNaN(a) && !isNaN(b)) {
      const margin = (b - a) * 0.5;
      els.plotMin.value = (a - margin).toFixed(2);
      els.plotMax.value = (b + margin).toFixed(2);
    }
  }
  setStatus(`Loaded preset: <strong>${key}</strong>. Click <strong>Solve Root</strong> to compute.`);
}

els.presetBtns.forEach(btn => {
  btn.addEventListener('click', () => applyPreset(btn.dataset.preset));
});

// ============================================
// KEYPAD HANDLERS
// ============================================
function insertAtCursor(input, text) {
  const start = input.selectionStart;
  const end = input.selectionEnd;
  const value = input.value;
  input.value = value.slice(0, start) + text + value.slice(end);
  input.selectionStart = input.selectionEnd = start + text.length;
  input.focus();
  input.dispatchEvent(new Event('input', { bubbles: true }));
}

els.keypadBtns.forEach(btn => {
  btn.addEventListener('click', () => {
    const text = btn.dataset.insert;
    insertAtCursor(els.fx, text);
  });
});

// ============================================
// SCAN ROOTS
// ============================================
function scanRoots() {
  const exprStr = els.fx.value.trim();
  if (!exprStr) {
    setStatus('Error: Enter a function first.', 'error');
    return;
  }

  let fn;
  try {
    fn = buildEvaluator(exprStr);
  } catch (err) {
    setStatus(`Equation Error: ${err.message}`, 'error');
    return;
  }

  const xMin = parseFloat(els.plotMin.value) || -3;
  const xMax = parseFloat(els.plotMax.value) || 3;
  if (xMin >= xMax) {
    setStatus('Error: Invalid plot range.', 'error');
    return;
  }

  const SCAN_SAMPLES = 200;
  const brackets = [];
  let prevX = xMin;
  let prevY = fn(prevX);

  for (let i = 1; i <= SCAN_SAMPLES; i++) {
    const x = xMin + (xMax - xMin) * i / SCAN_SAMPLES;
    const y = fn(x);

    if (isFinite(prevY) && isFinite(y) && prevY * y <= 0) {
      brackets.push({ a: prevX, b: x, fa: prevY, fb: y });
    }
    prevX = x;
    prevY = y;
  }

  if (brackets.length === 0) {
    setStatus('No sign changes found in the current plot range.', 'warning');
    return;
  }

  const method = els.method.value;
  if (['bisection', 'falsepos', 'brent'].includes(method)) {
    els.valA.value = brackets[0].a.toFixed(6);
    els.valB.value = brackets[0].b.toFixed(6);
  } else if (method === 'newton') {
    const mid = (brackets[0].a + brackets[0].b) / 2;
    els.valA.value = mid.toFixed(6);
  } else if (['secant', 'fixedpoint'].includes(method)) {
    els.valA.value = brackets[0].a.toFixed(6);
    els.valB.value = brackets[0].b.toFixed(6);
  }

  const msg = `Found ${brackets.length} bracket(s): ` +
    brackets.map((b, i) => `[${fmt(b.a,4)}, ${fmt(b.b,4)}]`).join(', ');
  setStatus(msg, 'success');

  plotFunction(null, brackets[0]);
}

els.scanRootsBtn.addEventListener('click', scanRoots);

// ============================================
// COMPARE METHODS
// ============================================
function compareMethods() {
  const exprStr = els.fx.value.trim();
  const tol = parseFloat(els.tol.value);
  const maxIter = parseInt(els.maxIter.value, 10);

  if (!exprStr || isNaN(tol) || tol <= 0 || isNaN(maxIter) || maxIter < 1) {
    setStatus('Error: Please enter a valid equation, positive tolerance, and max iterations.', 'error');
    return;
  }

  let fn;
  try {
    fn = buildEvaluator(exprStr);
  } catch (err) {
    setStatus(`Equation Error: ${err.message}`, 'error');
    return;
  }

  const results = {};

  try {
    const a = parseFloat(els.valA.value);
    const b = parseFloat(els.valB.value);
    if (!isNaN(a) && !isNaN(b) && a < b) {
      const res = bisection(fn, a, b, tol, maxIter);
      results.bisection = {
        root: res.root,
        iterations: res.iterations,
        error: res.rows[res.rows.length - 1]?.error ?? NaN,
        converged: res.converged,
        fRoot: fn(res.root)
      };
    }
  } catch (e) {
    results.bisection = { error: e.message };
  }

  try {
    const a = parseFloat(els.valA.value);
    const b = parseFloat(els.valB.value);
    if (!isNaN(a) && !isNaN(b) && a < b) {
      const res = falsePosition(fn, a, b, tol, maxIter);
      results.falsepos = {
        root: res.root,
        iterations: res.iterations,
        error: res.rows[res.rows.length - 1]?.error ?? NaN,
        converged: res.converged,
        fRoot: fn(res.root)
      };
    }
  } catch (e) {
    results.falsepos = { error: e.message };
  }

  try {
    const a = parseFloat(els.valA.value);
    const b = parseFloat(els.valB.value);
    if (!isNaN(a) && !isNaN(b) && a < b) {
      const res = brentMethod(fn, a, b, tol, maxIter);
      results.brent = {
        root: res.root,
        iterations: res.iterations,
        error: res.rows[res.rows.length - 1]?.error ?? NaN,
        converged: res.converged,
        fRoot: fn(res.root)
      };
    }
  } catch (e) {
    results.brent = { error: e.message };
  }

  try {
    const x0 = parseFloat(els.valA.value);
    if (!isNaN(x0)) {
      const res = newtonRaphson(fn, x0, tol, maxIter);
      results.newton = {
        root: res.root,
        iterations: res.iterations,
        error: res.rows[res.rows.length - 1]?.error ?? NaN,
        converged: res.converged,
        fRoot: fn(res.root)
      };
    }
  } catch (e) {
    results.newton = { error: e.message };
  }

  try {
    const x0 = parseFloat(els.valA.value);
    const x1 = parseFloat(els.valB.value);
    if (!isNaN(x0) && !isNaN(x1)) {
      const res = secant(fn, x0, x1, tol, maxIter);
      results.secant = {
        root: res.root,
        iterations: res.iterations,
        error: res.rows[res.rows.length - 1]?.error ?? NaN,
        converged: res.converged,
        fRoot: fn(res.root)
      };
    }
  } catch (e) {
    results.secant = { error: e.message };
  }

  try {
    const x0 = parseFloat(els.valA.value);
    if (!isNaN(x0)) {
      let gFn = buildEvaluator(els.fx.value.trim());
      const res = fixedPointIteration(gFn, x0, tol, maxIter);
      results.fixedpoint = {
        root: res.root,
        iterations: res.iterations,
        error: res.rows[res.rows.length - 1]?.error ?? NaN,
        converged: res.converged,
        fRoot: fn(res.root)
      };
    }
  } catch (e) {
    results.fixedpoint = { error: e.message };
  }

  const headers = ['Method', 'Root', 'Iterations', 'Final Error', 'f(root)', 'Converged'];
  const rows = [];

  for (const [method, data] of Object.entries(results)) {
    if (data.error) {
      rows.push([method.charAt(0).toUpperCase() + method.slice(1), '—', '—', '—', '—', `Error: ${data.error}`]);
    } else {
      rows.push([
        method.charAt(0).toUpperCase() + method.slice(1),
        fmt(data.root),
        data.iterations,
        fmt(data.error),
        fmt(data.fRoot, 4),
        data.converged ? '✓ Yes' : '✗ No'
      ]);
    }
  }

  let note = '';
  const convergedMethods = Object.entries(results).filter(([_, d]) => d.converged);
  if (convergedMethods.length >= 2) {
    convergedMethods.sort((a, b) => a[1].iterations - b[1].iterations);
    note = ` | Fastest: ${convergedMethods[0][0]} (${convergedMethods[0][1].iterations} iter)`;
  }

  renderTable(headers, rows);
  setStatus(`Comparison complete.${note}`, 'success');
  plotFunction(lastRoot, lastBracket, lastNewtonHistory);
}

els.compareBtn.addEventListener('click', compareMethods);

// ============================================
// EXPORT CSV
// ============================================
function exportCSV() {
  const headers = els.tableHead.querySelectorAll('th');
  const rows = els.tableBody.querySelectorAll('tr');

  if (headers.length === 0 || rows.length === 0) {
    setStatus('No data to export. Run a computation first.', 'warning');
    return;
  }

  const headerRow = Array.from(headers).map(th => `"${th.textContent}"`).join(',');
  const dataRows = Array.from(rows).map(tr => {
    const cells = tr.querySelectorAll('td');
    return Array.from(cells).map(td => `"${td.textContent}"`).join(',');
  });

  const csv = [headerRow, ...dataRows].join('\n');
  const blob = new Blob([csv], { type: 'text/csv;charset=utf-8;' });
  const link = document.createElement('a');
  const url = URL.createObjectURL(blob);
  link.href = url;
  link.download = `iterations_${els.method.value}_${Date.now()}.csv`;
  link.click();
  URL.revokeObjectURL(url);
  setStatus('CSV exported successfully.', 'success');
}

els.exportCsvBtn.addEventListener('click', exportCSV);

// ============================================
// METHOD FIELD TOGGLE
// ============================================
function toggleMethodFields() {
  const method = els.method.value;

  const isBracket = ['bisection', 'falsepos', 'brent'].includes(method);
  const isSingleGuess = method === 'newton';
  const isTwoGuess = ['secant', 'fixedpoint'].includes(method);

  if (isBracket) {
    els.labelA.textContent = 'Lower Bound (a)';
    els.labelB.textContent = 'Upper Bound (b)';
    els.fieldB.hidden = false;
    els.valB.required = true;
    els.fx.placeholder = 'e.g., x^3 - x - 2';
  } else if (isSingleGuess) {
    els.labelA.textContent = 'Initial Guess (x₀)';
    els.fieldB.hidden = true;
    els.valB.required = false;
    els.fx.placeholder = 'e.g., x^3 - x - 2';
  } else if (method === 'fixedpoint') {
    els.labelA.textContent = 'Initial Guess (x₀)';
    els.fieldB.hidden = true;
    els.valB.required = false;
    els.fx.placeholder = 'e.g., cos(x) or (x + 2/x)/2 for √2';
  } else if (['secant'].includes(method)) {
    els.labelA.textContent = 'First Guess (x₀)';
    els.labelB.textContent = 'Second Guess (x₁)';
    els.fieldB.hidden = false;
    els.valB.required = true;
    els.fx.placeholder = 'e.g., x^3 - x - 2';
  } else {
    els.valA.type = 'number';
    els.valA.step = 'any';
  }
}

// ============================================
// SOLVE (Main Entry)
// ============================================
function solveRoot() {
  const method = els.method.value;
  const exprStr = els.fx.value.trim();
  const tol = parseFloat(els.tol.value) || 0.0001;
  const maxIter = parseInt(els.maxIter.value, 10) || 50;

  if (!els.tol.value || isNaN(parseFloat(els.tol.value))) els.tol.value = '0.0001';
  if (!els.maxIter.value || isNaN(parseInt(els.maxIter.value, 10))) els.maxIter.value = '50';

  els.fx.style.borderColor = '';
  els.fx.classList.remove('error', 'warning', 'valid');
  els.valA.style.borderColor = '';
  els.valB.style.borderColor = '';

  if (!exprStr || tol <= 0 || maxIter < 1) {
    setStatus('Error: Please enter a valid equation, positive tolerance, and max iterations.', 'error');
    return;
  }

  let fn;
  try {
    fn = buildEvaluator(exprStr);
    fn(1);
  } catch (err) {
    setStatus(`Equation Error: ${err.message}`, 'error');
    return;
  }

  try {
    if (method === 'bisection') {
      const a = parseFloat(els.valA.value);
      const b = parseFloat(els.valB.value);
      if (isNaN(a) || isNaN(b)) throw new Error('Bounds must be valid numbers');

      const analysis = EdgeCaseAnalyzer.analyze(fn, a, b);
      const warnMsgs = analysis.issues.filter(i => i.severity === 'warning').map(i => i.message);
      const infoMsgs = analysis.issues.filter(i => i.severity === 'info').map(i => i.message);
      const errorMsgs = analysis.issues.filter(i => i.severity === 'error').map(i => i.message);

      if (errorMsgs.length) {
        setStatus(`Analysis: ${errorMsgs.join('; ')}`, 'error');
        return;
      }
      if (warnMsgs.length || infoMsgs.length) {
        console.warn('[Analysis]', [...warnMsgs, ...infoMsgs].join('; '));
      }

      const { rows, root, iterations, converged, history } = bisection(fn, a, b, tol, maxIter);
      const displayRows = rows.map(r => [r.iter, fmt(r.a), fmt(r.b), fmt(r.c), fmt(r.fc), fmt(r.error)]);
      const convIdx = rows.findIndex(r => r.converged);
      renderTable(['Iter', 'a', 'b', 'c (mid)', 'f(c)', 'Error'], displayRows, convIdx);

      lastRoot = root;
      lastMethod = 'bisection';
      lastBracket = { a, b };
      lastNewtonHistory = null;

      if (converged) {
        setStatus(
          `✓ Converged (Bisection) | Root ≈ ${fmt(root)} | Iterations: ${iterations} | f(root) = ${fmt(fn(root), 4)} | Final interval: ${fmt(rows[iterations-1].intervalWidth)}`,
          'success'
        );
      } else {
        setStatus(
          `⚠ Max iterations (${maxIter}) reached. Best estimate: ${fmt(root)}. Consider increasing iterations or tolerance.`,
          'warning'
        );
      }
      plotFunction(root, { a, b });
      showConvergenceAnalysis(history, root, iterations);
    }
    else if (method === 'falsepos') {
      const a = parseFloat(els.valA.value);
      const b = parseFloat(els.valB.value);
      if (isNaN(a) || isNaN(b)) throw new Error('Bounds must be valid numbers');

      const { rows, root, iterations, converged, history } = falsePosition(fn, a, b, tol, maxIter);
      const displayRows = rows.map(r => [r.iter, fmt(r.a), fmt(r.b), fmt(r.c), fmt(r.fc), fmt(r.error)]);
      const convIdx = rows.findIndex(r => r.converged);
      renderTable(['Iter', 'a', 'b', 'c (regula falsi)', 'f(c)', 'Error'], displayRows, convIdx);

      lastRoot = root;
      lastMethod = 'falsepos';
      lastBracket = { a, b };
      lastNewtonHistory = null;

      if (converged) {
        setStatus(
          `✓ Converged (False Position) | Root ≈ ${fmt(root)} | Iterations: ${iterations} | f(root) = ${fmt(fn(root), 4)}`,
          'success'
        );
      } else {
        setStatus(
          `⚠ Max iterations (${maxIter}) reached. Best estimate: ${fmt(root)}.`,
          'warning'
        );
      }
      plotFunction(root, { a, b });
      showConvergenceAnalysis(history, root, iterations);
    }
    else if (method === 'brent') {
      const a = parseFloat(els.valA.value);
      const b = parseFloat(els.valB.value);
      if (isNaN(a) || isNaN(b)) throw new Error('Bounds must be valid numbers');

      const { rows, root, iterations, converged, history } = brentMethod(fn, a, b, tol, maxIter);
      const displayRows = rows.map(r => [r.iter, fmt(r.a), fmt(r.b), fmt(r.c), fmt(r.fc), fmt(r.error)]);
      const convIdx = rows.findIndex(r => r.converged);
      renderTable(['Iter', 'a', 'b', 'xₙ', 'f(xₙ)', 'Error'], displayRows, convIdx);

      lastRoot = root;
      lastMethod = 'brent';
      lastBracket = { a, b };
      lastNewtonHistory = null;

      if (converged) {
        setStatus(
          `✓ Converged (Brent's Method) | Root ≈ ${fmt(root)} | Iterations: ${iterations} | f(root) = ${fmt(fn(root), 4)}`,
          'success'
        );
      } else {
        setStatus(
          `⚠ Max iterations (${maxIter}) reached. Best estimate: ${fmt(root)}.`,
          'warning'
        );
      }
      plotFunction(root, { a, b });
      showConvergenceAnalysis(history, root, iterations);
    }
    else if (method === 'newton') {
      const x0 = parseFloat(els.valA.value);
      if (isNaN(x0)) throw new Error('Initial guess must be a valid number');

      const { rows, root, iterations, converged, history } = newtonRaphson(fn, x0, tol, maxIter);
      const displayRows = rows.map(r => [r.iter, fmt(r.x), fmt(r.fx), fmt(r.dfx), fmt(r.error)]);
      const convIdx = rows.findIndex(r => r.converged);
      renderTable(['Iter', 'xₙ', 'f(xₙ)', "f'(xₙ)", 'Error'], displayRows, convIdx);

      lastRoot = root;
      lastMethod = 'newton';
      lastBracket = null;
      lastNewtonHistory = history;

      if (converged) {
        setStatus(
          `✓ Converged (Newton-Raphson) | Root ≈ ${fmt(root)} | Iterations: ${iterations} | f(root) = ${fmt(fn(root), 4)}`,
          'success'
        );
      } else {
        setStatus(
          `⚠ Max iterations (${maxIter}) reached. Best estimate: ${fmt(root)}. Try different initial guess or increase iterations.`,
          'warning'
        );
      }
      plotFunction(root, null, history);
      showConvergenceAnalysis(history, root, iterations);
    }
    else if (method === 'secant') {
      const x0 = parseFloat(els.valA.value);
      const x1 = parseFloat(els.valB.value);
      if (isNaN(x0) || isNaN(x1)) throw new Error('Both initial guesses must be valid numbers');

      const { rows, root, iterations, converged, history } = secant(fn, x0, x1, tol, maxIter);
      const displayRows = rows.map(r => [r.iter, fmt(r.xPrev), fmt(r.xCurr), fmt(r.fPrev), fmt(r.fCurr), fmt(r.xNext), fmt(r.error)]);
      const convIdx = rows.findIndex(r => r.converged);
      renderTable(['Iter', 'xₙ₋₁', 'xₙ', 'f(xₙ₋₁)', 'f(xₙ)', 'xₙ₊₁', 'Error'], displayRows, convIdx);

      lastRoot = root;
      lastMethod = 'secant';
      lastBracket = null;
      lastNewtonHistory = history;

      if (converged) {
        setStatus(
          `✓ Converged (Secant) | Root ≈ ${fmt(root)} | Iterations: ${iterations} | f(root) = ${fmt(fn(root), 4)}`,
          'success'
        );
      } else {
        setStatus(
          `⚠ Max iterations (${maxIter}) reached. Best estimate: ${fmt(root)}.`,
          'warning'
        );
      }
      plotFunction(root, null, history);
      showConvergenceAnalysis(history, root, iterations);
    }
    else if (method === 'fixedpoint') {
      const x0 = parseFloat(els.valA.value);
      if (isNaN(x0)) throw new Error('Initial guess x₀ must be a valid number');

      let gFn;
      try {
        gFn = buildEvaluator(els.fx.value.trim());
      } catch (err) {
        setStatus(`Equation Error for g(x): ${err.message}`, 'error');
        return;
      }

      const { rows, root, iterations, converged, history } = fixedPointIteration(gFn, x0, tol, maxIter);
      const displayRows = rows.map(r => [r.iter, fmt(r.x), fmt(r.gx), fmt(r.error)]);
      const convIdx = rows.findIndex(r => r.converged);
      renderTable(['Iter', 'xₙ', 'g(xₙ)', 'Error'], displayRows, convIdx);

      lastRoot = root;
      lastMethod = 'fixedpoint';
      lastBracket = null;
      lastNewtonHistory = history;

      const gPrime = numericalDerivative(gFn, root);
      const convergenceNote = Math.abs(gPrime) < 1 ? ' | |g\'(root)| < 1 ✓' : ' | |g\'(root)| ≥ 1 ✗ (may not converge)';

      if (converged) {
        setStatus(
          `✓ Converged (Fixed Point) | Root ≈ ${fmt(root)} | Iterations: ${iterations} | g(root) = ${fmt(gFn(root), 4)}${convergenceNote}`,
          'success'
        );
      } else {
        setStatus(
          `⚠ Max iterations (${maxIter}) reached. Best estimate: ${fmt(root)}.${convergenceNote}`,
          'warning'
        );
      }
      plotFunction(root);
      showConvergenceAnalysis(history, root, iterations);
    }
  } catch (err) {
    setStatus(`Computation Error: ${err.message}`, 'error');
    els.tableHead.innerHTML = '';
    els.tableBody.innerHTML = '';
    els.tableEmpty.hidden = false;
  }
}

// ============================================
// CONVERGENCE ANALYSIS
// ============================================
function showConvergenceAnalysis(history, root, iterations) {
  const panel = document.getElementById('analysisContent');
  if (!panel) return;

  const analysis = analyzeConvergence(history, root);
  if (!analysis) {
    panel.innerHTML = '<p class="analysis-placeholder">Insufficient iteration history for convergence analysis (need ≥ 4 iterations).</p>';
    return;
  }

  const order = analysis.estimatedOrder;
  const orderClass = order ? (order >= 1.8 ? 'success' : order >= 1.2 ? 'warning' : 'error') : '';
  const orderText = order ? order.toFixed(2) : 'N/A';
  const theoryOrder = {
    bisection: 1, falsepos: 1, secant: 1.618, newton: 2, fixedpoint: 1, brent: 1.618
  }[lastMethod] || '?';

  const iterCount = (typeof iterations === 'number' && iterations > 0) ? iterations : (history.length > 0 ? history.length - 1 : 'N/A');

  panel.innerHTML = `
    <div class="analysis-grid">
      <div class="analysis-item">
        <div class="analysis-item__label">Estimated Order (p)</div>
        <div class="analysis-item__value ${orderClass}">${orderText}</div>
      </div>
      <div class="analysis-item">
        <div class="analysis-item__label">Theoretical Order</div>
        <div class="analysis-item__value">${theoryOrder}</div>
      </div>
      <div class="analysis-item">
        <div class="analysis-item__label">Asymptotic Constant</div>
        <div class="analysis-item__value">${analysis.asymptoticConstant ? fmt(analysis.asymptoticConstant, 4) : 'N/A'}</div>
      </div>
      <div class="analysis-item">
        <div class="analysis-item__label">Final Error</div>
        <div class="analysis-item__value">${fmt(analysis.finalError)}</div>
      </div>
      <div class="analysis-item">
        <div class="analysis-item__label">Iterations Used</div>
        <div class="analysis-item__value">${iterCount}</div>
      </div>
      <div class="analysis-item">
        <div class="analysis-item__label">Method</div>
        <div class="analysis-item__value">${lastMethod}</div>
      </div>
    </div>
    ${analysis.estimatedOrder ? `
      <div style="margin-top: var(--space-3); padding: var(--space-3); background: var(--bg-surface); border-radius: var(--radius-sm); font-size: 0.75rem; color: var(--text-secondary);">
        <strong>Interpretation:</strong> 
        ${order >= 1.8 ? 'Quadratic/superlinear convergence ✓' : 
          order >= 1.2 ? 'Superlinear convergence' : 
          order >= 1.0 ? 'Linear convergence' : 'Sublinear (slow)'}
        ${order && theoryOrder && Math.abs(order - theoryOrder) > 0.5 ? 
          ' | <span class="warning">⚠ Deviates from theory — check for multiple roots or rounding errors</span>' : ''}
      </div>
    ` : ''}
  `;
}

function analyzeConvergence(history, root) {
  if (!history || history.length < 4) return null;

  const errors = history.map(x => Math.abs(x - root)).filter(e => e > 0);
  if (errors.length < 3) return null;

  const orders = [];
  for (let i = 2; i < errors.length; i++) {
    const ratio1 = errors[i] / errors[i - 1];
    const ratio2 = errors[i - 1] / errors[i - 2];
    if (ratio1 > 0 && ratio2 > 0) {
      const p = Math.log(ratio1) / Math.log(ratio2);
      if (isFinite(p) && p > 0 && p < 10) orders.push(p);
    }
  }

  const avgOrder = orders.length ? orders.reduce((a, b) => a + b, 0) / orders.length : null;
  const finalError = errors[errors.length - 1];

  return {
    estimatedOrder: avgOrder,
    asymptoticConstant: avgOrder ? errors[errors.length - 1] / Math.pow(errors[errors.length - 2], avgOrder) : null,
    finalError,
    errorHistory: errors
  };
}

// ============================================
// EVENT LISTENERS
// ============================================
els.form.addEventListener('submit', (e) => { e.preventDefault(); solveRoot(); });
els.clearBtn.addEventListener('click', clearOutput);
els.plotBtn.addEventListener('click', () => plotFunction());
els.method.addEventListener('change', () => {
  toggleMethodFields();
  clearOutput();
});

els.presetBtns.forEach(btn => {
  btn.addEventListener('click', () => applyPreset(btn.dataset.preset));
  btn.addEventListener('keydown', (e) => { if (e.key === 'Enter' || e.key === ' ') { e.preventDefault(); btn.click(); } });
});

els.scanRootsBtn.addEventListener('click', scanRoots);
els.compareBtn.addEventListener('click', compareMethods);
els.exportCsvBtn.addEventListener('click', exportCSV);

els.tol.addEventListener('blur', () => {
  const v = parseFloat(els.tol.value);
  if (!els.tol.value || isNaN(v) || v <= 0) els.tol.value = '0.0001';
});
els.maxIter.addEventListener('blur', () => {
  const v = parseInt(els.maxIter.value, 10);
  if (!els.maxIter.value || isNaN(v) || v < 1) els.maxIter.value = '50';
});

let validationTimeout;
els.fx.addEventListener('input', () => {
  clearTimeout(validationTimeout);
  validationTimeout = setTimeout(() => {
    try {
      const { normalized, valid, errors, warnings } = InputNormalizer.preprocess(els.fx.value);
      const hint = els.fxHint;
      if (!valid) {
        els.fx.style.borderColor = '#ff4d6a';
        els.fx.title = errors.join('\n');
        hint.textContent = `✗ ${errors.join('; ')}`;
        hint.className = 'form__hint error';
      } else if (warnings.length) {
        els.fx.style.borderColor = '#ffc857';
        els.fx.title = warnings.join('\n');
        hint.textContent = `⚠ ${warnings.join('; ')} | Normalized: ${normalized}`;
        hint.className = 'form__hint warning';
      } else {
        els.fx.style.borderColor = '';
        els.fx.title = '';
        if (normalized !== els.fx.value.trim()) {
          hint.textContent = `Normalized: ${normalized}`;
          hint.className = 'form__hint valid';
        } else {
          hint.textContent = '';
          hint.className = 'form__hint';
        }
      }
    } catch (e) {
      els.fx.style.borderColor = '#ff4d6a';
      els.fx.title = e.message;
      els.fxHint.textContent = `✗ ${e.message}`;
      els.fxHint.className = 'form__hint error';
    }
  }, 300);
});

// ============================================
// INITIAL SETUP
// ============================================
toggleMethodFields();
resizeCanvas();
setStatus('Ready. Configure parameters and click <strong>Solve Root</strong>.');