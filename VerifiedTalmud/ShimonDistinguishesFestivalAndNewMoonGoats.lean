import VerifiedTalmud.Catalog
/-! 9b:5. Read the abbreviation as Shimon in the mishna. The translation specifies lack of awareness throughout. Restrict the predicate to the stated lapse. Other atoning functions are outside this comparison. -/
namespace Talmud.ShimonDistinguishesFestivalAndNewMoonGoats
open Catalog

def words : List String := ["ר\"ש", "אומר", "שעירי", "הרגלים", "מכפרין", "אבל", "לא", "שעירי", "ר\"ח", "וכו':"]

inductive Occasion where | festival | newMoon deriving DecidableEq
abbrev atones (day : Occasion) := day = .festival

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 0).take 1 = ["ר\"ש"]) else
  false

theorem textualCase  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 5 = ["ר\"ש", "אומר", "שעירי", "הרגלים", "מכפרין"]) ∧
    (atones .festival ∧ ¬ atones .newMoon) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (o : Occasion) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 5).take 4 = ["אבל", "לא", "שעירי", "ר\"ח"]) ∧
    (¬ atones o ↔ o = .newMoon) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.ShimonDistinguishesFestivalAndNewMoonGoats
