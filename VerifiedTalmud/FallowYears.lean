import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 29a:10. Ḥama reports Huna's exception to contiguity in a district with customary fallow years.
MODEL: Three complete harvest years. Compare ordinary consecutive use with strict alternation as in the English gloss.
-/
namespace Talmud.FallowYears
open Catalog

def qualifies (v : Person) (fallow : Bool) (a b c : Nat) :=
  v=«rav-huna» ∧ b=a+(if fallow then 2 else 1) ∧ c=b+(if fallow then 2 else 1)

theorem span (a b c : Nat) (f : Bool) (h : qualifies «rav-huna» f a b c) :
    c+1-a=(if f then 5 else 3) ∧ 2*b=a+c := by
  cases f <;> simp [qualifies] at * <;> omega

theorem separation (a b c : Nat) (h : qualifies «rav-huna» true a b c) :
    ¬qualifies «rav-huna» false a b c ∧ c=a+4 := by
  simp [qualifies] at *; omega

end Talmud.FallowYears
