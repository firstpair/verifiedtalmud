import VerifiedTalmud.Catalog
/-! 73a:2–3. The flags mark immersion up to the handle’s final size and a handle that will be cut. What stands to be cut counts as cut, so immersion to the final size suffices. The flags mark the immersion of the whole handle and of the rest of the vessel. The Rabbis require all of it to be immersed. -/
namespace Talmud.HandlesThatWillBeCut
open Catalog

def paragraph2 : List String := ["כמאן", "כרבי", "מאיר", "דתנן", "כל", "ידות", "הכלים", "שהן", "ארוכות", "ועתיד", "לקצצן", "מטביל", "עד", "מקום", "מדה", "(דברי", "ר\"מ"]
def paragraph3 : List String := ["וחכמים", "אומרים)", "עד", "שיטביל", "את", "כולו"]

def words : List String := paragraph2 ++ paragraph3
abbrev enoughMeir (toFinalSize willBeCut : Bool) := toFinalSize && willBeCut
abbrev purifiedRabbis (handleIn restIn : Bool) := handleIn && restIn

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 1).take 2 = ["כרבי", "מאיר"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 9).take 6 = ["ועתיד", "לקצצן", "מטביל", "עד", "מקום", "מדה"]) ∧
    (enoughMeir true true = true ∧ enoughMeir t false = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 19).take 4 = ["עד", "שיטביל", "את", "כולו"]) ∧
    (purifiedRabbis true true = true ∧ purifiedRabbis false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.HandlesThatWillBeCut
