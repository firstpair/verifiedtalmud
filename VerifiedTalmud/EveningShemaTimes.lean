import VerifiedTalmud.Catalog
/-! 2b:8. Let m be the hour people sit to eat on Sabbath eve and s the appearance of the stars. Assume m precedes s. The passage itself weighs how the two times relate. Any moment after the appearance of the stars still satisfies the sign. -/
namespace Talmud.EveningShemaTimes
open Catalog

def words : List String := ["ורמינהו", "מאימתי", "מתחילין", "לקרות", "קריאת", "שמע", "בערבית", "משעה", "שבני", "אדם", "נכנסין", "לאכול", "פתן", "בערבי", "שבתות", "דברי", "רבי", "מאיר", "וחכמים", "אומרים", "משעה", "שהכהנים", "זכאין", "לאכול", "בתרומתן", "סימן", "לדבר", "צאת", "הכוכבים.", "ואף", "על", "פי", "שאין", "ראיה", "לדבר", "זכר", "לדבר", "שנאמר", "ואנחנו", "עושים", "במלאכה", "וחצים", "מחזיקים", "ברמחים", "מעלות", "השחר", "עד", "צאת", "הכוכבים", "ואומר", "והיו", "לנו", "הלילה", "משמר", "והיום", "מלאכה"]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 17).take 1 = ["מאיר"]) else
  false

theorem textualCase (m s t : Nat) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 7).take 11 = ["משעה", "שבני", "אדם", "נכנסין", "לאכול", "פתן", "בערבי", "שבתות", "דברי", "רבי", "מאיר"]) ∧
    (m < s → ((m ≤ t ∧ ¬ s ≤ t) ↔ (m ≤ t ∧ t < s))) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (s t k : Nat) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 25).take 4 = ["סימן", "לדבר", "צאת", "הכוכבים."]) ∧
    (s ≤ t → s ≤ t + k) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.EveningShemaTimes
