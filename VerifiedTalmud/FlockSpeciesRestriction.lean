import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 9a:15-18. Rava requires both species of the flock. Mani locates an exclusion in age and sex instead.
MODEL: Compare lamb and kid candidates using first year and male status, with an alternative limited to sheep. Isolate only the proposed textual filters.
-/
namespace Talmud.FlockSpeciesRestriction
open Catalog

def test (v : Person) (speciesExclusion sheep firstYear male : Prop) := v=«rava» ∧ firstYear ∧ male ∧ (¬speciesExclusion ∨ sheep)

def attribution15 : List String := ["מתקיף", "לה", "רב", "[יימר]", "בריה", "דרב", "הילל", "וממאי", "דבמותר", "פסח", "כתיב", "דילמא", "במותר", "אשם", "כתיב"]
def attribution17 : List String := ["מתקיף", "לה", "ר'", "אבין", "בר", "חייא", "ואיתימא", "ר'", "אבין", "בר", "כהנא", "בכל", "אתר", "את", "אמרת", "מן", "להוציא", "וכאן", "מן", "לרבות"]

def participant (p : Person) : Bool :=
  if p = «rav-yeimar-b-rav-hillel» then decide ((attribution15.drop 2).take 5 = ["רב", "[יימר]", "בריה", "דרב", "הילל"]) else
  if p = «rebbi-abun-b-rebbi-hiyya» then decide ((attribution17.drop 3).take 3 = ["אבין", "בר", "חייא"]) else
  if p = «rebbi-abbin-b-cahana» then decide ((attribution17.drop 8).take 3 = ["אבין", "בר", "כהנא"]) else
  false

theorem criterion (s f m : Prop) :
    (participant «rav-yeimar-b-rav-hillel» = true ∧
     participant «rebbi-abun-b-rebbi-hiyya» = true ∧
     participant «rebbi-abbin-b-cahana» = true) ∧
    (test «rava» False s f m ∧ ¬test «rava» True s f m ↔ ¬s ∧ f ∧ m) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (f m : Prop) :
    (participant «rav-yeimar-b-rav-hillel» = true ∧
     participant «rebbi-abun-b-rebbi-hiyya» = true ∧
     participant «rebbi-abbin-b-cahana» = true) ∧
    (test «rava» False True f m ∧ test «rava» False False f m ↔ f ∧ m) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.FlockSpeciesRestriction
