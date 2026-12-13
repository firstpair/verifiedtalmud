import VerifiedTalmud.Catalog
/-! 11b:12. Rabbi Elazar places Scripture and midrash on the same side of the blessing requirement. Of the three forms of study listed by Rabbi Elazar, only Mishnah falls outside this requirement. -/
namespace Talmud.StudyBlessingMiddleBoundary
open Catalog

def words : List String := ["ור'", "אלעזר", "אמר", "למקרא", "ולמדרש", "צריך", "לברך", "למשנה", "א\"צ", "לברך"]

inductive Kind where | scripture | midrash | mishnah
def required : Kind → Bool | .scripture | .midrash => true | .mishnah => false

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 1).take 1 = ["אלעזר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 3).take 4 = ["למקרא", "ולמדרש", "צריך", "לברך"]) ∧
    (required .scripture = true ∧ required .midrash = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (k : Kind) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 7).take 3 = ["למשנה", "א\"צ", "לברך"]) ∧
    (required k = false ↔ k = .mishnah) := by
  refine ⟨by decide, ?_⟩
  cases k <;> simp [required]

end Talmud.StudyBlessingMiddleBoundary
