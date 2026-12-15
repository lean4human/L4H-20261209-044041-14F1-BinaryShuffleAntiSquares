/-
Source: Vamshi Jandhyala, Shuffle anti-squares of every even length from 24.
Git revision: 4e75e72e1fa8f92ce13e06dc70106348ecdea411

MIT License

Copyright (c) 2026 Vamshi Jandhyala

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
import Mathlib.Tactic.CasesM
import LeanProofs.Shuffle

/-- `W k = 0^(k+5) 1 0^2 1^4 0^(k+4) 1^3 0 1^4`: length 2k + 24, twelve 1s. -/
def W (k : Nat) : List Bool := ofGaps [k + 5, 2, 0, 0, 0, k + 4, 0, 0, 1, 0, 0, 0, 0]
