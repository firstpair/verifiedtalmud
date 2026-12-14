import VerifiedTalmud.Catalog
/-! 111b:11–12. The first flag says the man is her husband, the second that she dies while married to him. Then he inherits her. The first flag says the woman inherited land, the second that her husband is from another tribe. The verse forbidding such marriages speaks of land passing through the husband, which presupposes that he inherits her. -/
namespace Talmud.HusbandInheritsHisWife
open Catalog

def paragraph11 : List String := ["והאי", "תנא", "מייתי", "לה", "מהכא", "דתניא", "וירש", "אותה", "מלמד", "שהבעל", "יורש", "את", "אשתו", "דברי", "ר\"ע"]
def paragraph12 : List String := ["רבי", "ישמעאל", "אומר", "אינו", "צריך", "הרי", "הוא", "אומר", "(במדבר", "לו,", "ח)", "וכל", "בת", "יורשת", "נחלה", "ממטות", "בני", "ישראל", "לאחד", "ממשפחת", "וגו'", "בהסבת", "הבעל", "הכתוב", "מדבר"]

def words : List String := paragraph11 ++ paragraph12
abbrev husbandInherits (married diedMarried : Bool) := married && diedMarried
abbrev tribalTransfer (heiress husbandOtherTribe : Bool) := heiress && husbandOtherTribe

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 13).take 2 = ["דברי", "ר\"ע"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 15).take 5 = ["רבי", "ישמעאל", "אומר", "אינו", "צריך"]) else
  false

theorem textualCase (m d : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 8).take 5 = ["מלמד", "שהבעל", "יורש", "את", "אשתו"]) ∧
    (husbandInherits m d = true ↔ m = true ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases d <;> decide

theorem consequence (h o : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 36).take 4 = ["בהסבת", "הבעל", "הכתוב", "מדבר"]) ∧
    (tribalTransfer h o = true ↔ h = true ∧ o = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases o <;> decide

end Talmud.HusbandInheritsHisWife
