import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 79a:12. Rav Hisda reports Rav Ketina’s exclusion of a sixty-year sale from Jubilee return.
MODEL: Represent contractual return by the date sixty years from sale. Compare a hypothetical premature return at an intervening Jubilee to the independent expiration.
-/
namespace Talmud.SixtyYearReversion
open Catalog

def test (v w : Person) (s j e : Nat) := v=«rav-chisda» ∧ w=«rav-ketina» ∧ (e=s+60 ∧ s<j ∧ j<e)

theorem criterion (s j e : Nat) (h : test «rav-chisda» «rav-ketina» s j e) :
    0<e-j ∧ (j-s)+(e-j)=60 := by
  simp [test,«rav-chisda»,«rav-ketina»] at * <;> grind

theorem boundary (s j k e : Nat) (h : test «rav-chisda» «rav-ketina» s j e) (q : j<k) :
    test «rav-chisda» «rav-ketina» s k e ↔ k-j<e-j := by
  simp [test,«rav-chisda»,«rav-ketina»] at * <;> grind

end Talmud.SixtyYearReversion
