import VerifiedTalmud.Catalog
/-! 46b:8–9. The flags mark keeping one’s dead overnight and having buried him. “You shall surely bury him” makes the delay a transgression. There the verse is only a hint that burial is a Torah duty, for every dead person and not only the executed. The flags mark an executed man and an ordinary dead person. -/
namespace Talmud.BuryingOnTheSameDay
open Catalog

def paragraph8 : List String := ["ולא", "זו", "בלבד", "כו':", "א\"ר", "יוחנן", "משום", "ר\"ש", "בן", "יוחי", "מנין", "למלין", "את", "מתו", "שעובר", "עליו", "בל\"ת", "ת\"ל", "כי", "קבר", "תקברנו", "מכאן", "למלין", "את", "מתו", "שעובר", "בלא", "תעשה"]
def paragraph9 : List String := ["איכא", "דאמרי", "אמר", "רבי", "יוחנן", "משום", "ר\"ש", "בן", "יוחי", "רמז", "לקבורה", "מן", "התורה", "מניין", "ת\"ל", "כי", "קבר", "תקברנו", "מכאן", "רמז", "לקבורה", "מן", "התורה"]

def words : List String := paragraph8 ++ paragraph9
abbrev transgresses (leftOvernight buried : Bool) := leftOvernight && !buried
abbrev mustBury (executed ordinaryDead : Bool) := executed || ordinaryDead

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 31).take 3 = ["רבי", "יוחנן", "משום"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 7).take 4 = ["ר\"ש", "בן", "יוחי", "מנין"]) else
  false

theorem textualCase (o b : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 21).take 7 = ["מכאן", "למלין", "את", "מתו", "שעובר", "בלא", "תעשה"]) ∧
    (transgresses o b = true ↔ o = true ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases b <;> decide

theorem consequence (o : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 37).take 5 = ["רמז", "לקבורה", "מן", "התורה", "מניין"]) ∧
    (mustBury false o = true ↔ o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.BuryingOnTheSameDay
