import Mathlib

/-!
# An integral for the alternating modified Bessel sum

Source: https://mathoverflow.net/questions/69641

The question asks for a formula for $S_0$. The integral is the constant
Fourier coefficient of $\exp(x\cos t-y\cos(2t))$.

Reference: https://arxiv.org/abs/quant-ph/0608216v1.
-/

namespace OMA.S_mo_69641

open scoped Interval

noncomputable def besselI (n : ℤ) (x : ℝ) : ℝ :=
  ∑' k : ℕ, (x / 2) ^ (2 * k + n.natAbs) /
    ((k.factorial : ℝ) * ((k + n.natAbs).factorial : ℝ))

theorem main :
    ∀ x y : ℝ,
      HasSum
        (fun n : ℤ => (-1 : ℝ) ^ n.natAbs * besselI (2 * n) x * besselI n y)
        ((∫ t in -Real.pi..Real.pi,
          Real.exp (x * Real.cos t - y * Real.cos (2 * t))) / (2 * Real.pi)) := by
  sorry

end OMA.S_mo_69641
