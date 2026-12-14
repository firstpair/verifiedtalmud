import VerifiedTalmud.Catalog
/-! 66a:6–7. The first flag marks a curse with the divine name rather than an epithet; the second selects Rabbi Meir, who holds one liable even for an epithet. Rabbi Menaḥem son of Rabbi Yosei derives from “when he pronounces the Name” that the divine name is required. On Rabbi Meir’s view the curse is punishable either way. -/
namespace Talmud.CursingParentsByAnEpithet
open Catalog

def paragraph6 : List String := ["מתני׳", "המקלל", "אביו", "ואמו", "אינו", "חייב", "עד", "שיקללם", "בשם", "קללם", "בכנוי", "ר'", "מאיר", "מחייב", "וחכמים", "פוטרין:"]
def paragraph7 : List String := ["גמ׳", "מאן", "חכמים", "ר'", "מנחם", "בר'", "יוסי", "הוא", "דתניא", "ר'", "מנחם", "בר'", "יוסי", "אומר", "(ויקרא", "כד,", "טז)", "בנקבו", "שם", "יומת", "מה", "ת\"ל", "שם", "לימד", "על", "מקלל", "אביו", "ואמו", "שאינו", "חייב", "עד", "שיקללם", "בשם"]

def words : List String := paragraph6 ++ paragraph7
abbrev liable (withName meir : Bool) : Bool := withName || meir

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 12).take 1 = ["מאיר"]) else
  if p = «rabbi-menahem-b-r-yose» then decide ((words.drop 20).take 1 = ["מנחם"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-menahem-b-r-yose» = true ∧
     (words.drop 4).take 5 = ["אינו", "חייב", "עד", "שיקללם", "בשם"]) ∧
    (liable n false = true ↔ n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (n : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-menahem-b-r-yose» = true ∧
     (words.drop 33).take 4 = ["בנקבו", "שם", "יומת", "מה"]) ∧
    (liable n true = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.CursingParentsByAnEpithet
