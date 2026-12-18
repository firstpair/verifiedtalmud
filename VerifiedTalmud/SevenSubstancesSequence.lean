import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 49b:2-4. Rav Huna’s exception for the seven substances excludes unordered or simultaneous application.
MODEL: Represent the seven application times by discrete ticks in list order. Test strict increase without assuming fixed intervals.
-/
namespace Talmud.SevenSubstancesSequence
open Catalog

def test (v : Person) (a b c d e f g : Nat) := v=«rav-huna» ∧ (a<b ∧ b<c ∧ c<d ∧ d<e ∧ e<f ∧ f<g)

def attribution2 : List String := ["גמ׳", "אמר", "רבא", "אמר", "רב", "סחורא", "אמר", "רב", "הונא", "כל", "מקום", "ששנו", "חכמים", "דרך", "מניין", "אין", "מוקדם", "ומאוחר", "חוץ", "משבעה", "סמנין"]

def participant (p : Person) : Bool :=
  if p = «rava» then decide ((attribution2.drop 1).take 3 = ["אמר", "רבא", "אמר"]) else
  false

theorem criterion (a b c d e f g : Nat) (h : test «rav-huna» a b c d e f g) :
    (participant «rava» = true) ∧
    (a+6≤g ∧ a+3≤d ∧ d+3≤g) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (a b c d e f g : Nat) (h : test «rav-huna» a b c d e f g) (q : g=a+6) :
    (participant «rava» = true) ∧
    (b=a+1 ∧ c=a+2 ∧ d=a+3 ∧ e=a+4 ∧ f=a+5) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.SevenSubstancesSequence
