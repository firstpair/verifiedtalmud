import VerifiedTalmud.Catalog
/-! 2b:12–13. Hold the no-contact condition fixed. If Chullin is primary, the list of other disqualified persons in Zevachim explains repetition there. The pair tracks occurrence in Chullin and Zevachim. If Zevachim is primary then discussion of impurity in ordinary food explains inclusion in Chullin. With both neighboring discussions present, occurrence alone cannot identify the primary source. -/
namespace Talmud.TwoHomesForTheSameTeaching
open Catalog

def paragraph12 : List String := ["האי", "טמא", "במוקדשים", "מהכא", "נפקא", "מהתם", "נפקא", "כל", "הפסולין", "ששחטו", "שחיטתן", "כשרה", "שהשחיטה", "כשרה", "בזרים", "בנשים", "ובעבדים", "ובטמאים", "ואפילו", "בקדשי", "קדשים", "ובלבד", "שלא", "יהיו", "טמאין", "נוגעין", "בבשר"]
def paragraph13 : List String := ["הכא", "עיקר", "התם", "איידי", "דתנא", "שאר", "פסולין", "תנא", "נמי", "טמא", "במוקדשים", "ואב\"א", "התם", "עיקר", "דבקדשים", "קאי", "הכא", "איידי", "דתנא", "טמא", "בחולין", "תני", "נמי", "טמא", "במוקדשים"]

def words : List String := paragraph12 ++ paragraph13
abbrev appears1439 (herePrimary otherDisqualified ordinaryImpure : Bool) := (herePrimary || ordinaryImpure, !herePrimary || otherDisqualified)

theorem textualCase (z c : Bool) :
    ((words.drop 7).take 5 = ["כל", "הפסולין", "ששחטו", "שחיטתן", "כשרה"] ∧
     (words.drop 21).take 6 = ["ובלבד", "שלא", "יהיו", "טמאין", "נוגעין", "בבשר"] ∧
     (words.drop 27).take 7 = ["הכא", "עיקר", "התם", "איידי", "דתנא", "שאר", "פסולין"]) ∧
    (appears1439 true z c = (true,true) ↔ z = true) := by
  refine ⟨by decide, ?_⟩
  cases z <;> cases c <;> decide

theorem consequence (z c : Bool) :
    ((words.drop 38).take 10 = ["ואב\"א", "התם", "עיקר", "דבקדשים", "קאי", "הכא", "איידי", "דתנא", "טמא", "בחולין"]) ∧
    (appears1439 true z c = appears1439 false z c ↔ z = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases z <;> cases c <;> decide

end Talmud.TwoHomesForTheSameTeaching
