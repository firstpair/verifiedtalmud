import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.CommonRepentance
open Catalog

/- SOURCE: Yoma 86a:6.
MODELING: Eleazar ben Azaryah’s distinction between three branches and one common requirement. Count occurrences separately from kinds. -/

def scheme (p : Person) (branches : Nat) (shared : Nat) (total : Nat) := p=«rabbi-elazar-b-azaryah» ∧ branches=3 ∧ shared=1 ∧ total=branches+shared

def attribution6 : List String := ["שאל", "ר'", "מתיא", "בן", "חרש", "את", "ר'", "אלעזר", "בן", "עזריה", "ברומי", "שמעת", "ארבע'", "חלוקי", "כפרה", "שהיה", "רבי", "ישמעאל", "דורש", "אמר", "שלשה", "הן", "ותשובה", "עם", "כל", "אחד", "ואחד"]

def participant (p : Person) : Bool :=
  if p = «rabbi-mattia-b-heresh» then decide ((attribution6.drop 1).take 4 = ["ר'", "מתיא", "בן", "חרש"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((attribution6.drop 16).take 2 = ["רבי", "ישמעאל"]) else
  false

theorem countingDistinction (branches : Nat) (shared : Nat) (total : Nat) : (participant «rabbi-mattia-b-heresh» = true ∧
     participant «rabbi-yishmael-b-elisha» = true) ∧
    (scheme «rabbi-elazar-b-azaryah» branches shared total → total=4 ∧ branches<total) := by
  refine ⟨by decide, ?_⟩
  unfold scheme at *
  grind

theorem repeatedRequirement (branches : Nat) (shared : Nat) (total : Nat) : (participant «rabbi-mattia-b-heresh» = true ∧
     participant «rabbi-yishmael-b-elisha» = true) ∧
    (scheme «rabbi-elazar-b-azaryah» branches shared total → branches+branches=total+2) := by
  refine ⟨by decide, ?_⟩
  unfold scheme at *
  grind

end Talmud.CommonRepentance
