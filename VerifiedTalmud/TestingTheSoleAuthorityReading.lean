import VerifiedTalmud.Catalog
import VerifiedTalmud.TwoPartnersInAnnulment
/-! 67b:1–2, 67b:4–5, 67b:6–8. If the household verse by itself excludes earlier vows, repeating that exclusion cannot further narrow authority. The second reading identifies the language of becoming a wife with betrothal directly. Test the proposed inference that removing a second authority cannot reduce independent power. The earlier argument tests the symmetric hypothesis for the father. Compare a married husband’s action with a betrothed man acting together with the father on an eligible earlier vow. Assume the man acts and no ratification intervenes. -/
namespace Talmud.TestingTheSoleAuthorityReading
open Catalog

def paragraph1 : List String := ["ולאו", "ממילא", "שמעת", "מינה"]
def paragraph2 : List String := ["איבעית", "אימא", "דהויה", "קדושין", "משמע"]
def paragraph4 : List String := ["אימא", "אב", "ליבעי", "ארוס", "וארוס", "לחודיה", "מיפר", "וכי", "תימא", "אב", "דכתב", "רחמנא", "למה", "לי", "מיבעי", "ליה", "דאי", "הקים", "הקים"]
def paragraph5 : List String := ["א\"כ", "בית", "אישה", "נדרה", "למאי", "כתב", "ק\"ו", "ומה", "במקום", "אב", "ארוס", "מיפר", "לחודיה", "שלא", "במקום", "אב", "מיבעיא"]
def paragraph6 : List String := ["אימא", "(במדבר", "ל,", "יא)", "אם", "בית", "אישה", "נדרה", "לומר", "שאין", "הבעל", "מיפר", "בקודמין"]
def paragraph7 : List String := ["ומיניה", "ארוס", "מיפר", "בקודמין"]
def paragraph8 : List String := ["אלא", "לאו", "משום", "שותפותיה", "דאב"]
def context67ap6 : List String := ["אי", "משום", "נשואה", "קרא", "אחרינא", "כתיב", "(במדבר", "ל,", "יא)", "ואם", "בית", "אישה", "נדרה", "אימא", "תרוייהו", "בנשואה", "וכי", "תימא", "תרי", "קראי", "בנשואה", "למה", "לי", "למימר", "שאין", "הבעל", "מיפר", "בקודמין"]
def context67bp3 : List String := ["אימא", "אב", "לחודיה", "מיפר", "א\"כ", "(במדבר", "ל,", "ד)", "ואסרה", "איסר", "בית", "אביה", "יניא", "אותה", "למה", "לי", "השתא", "י\"ל", "במקום", "ארוס", "מיפר", "אב", "לחודיה", "שלא", "במקום", "ארוס", "מיבעיא"]
def context67ap5 : List String := ["ונערה", "המאורסה", "אביה", "ובעלה", "מפירין", "נדריה", "מנלן", "אמר", "רבה", "אמר", "קרא", "(במדבר", "ל,", "ז)", "ואם", "היו", "תהיה", "לאיש", "ונדריה", "עליה", "מכאן", "לנערה", "המאורסה", "שאביה", "ובעלה", "מפירין", "נדריה", "אימא", "האי", "קרא", "בנשואה", "כתיב"]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8

open TwoPartnersInAnnulment
def independently (fatherNeeded fatherActs : Bool) := !fatherNeeded || fatherActs

theorem allocation (m p : Bool) :
    ((context67ap6.drop 23).take 5 = ["למימר", "שאין", "הבעל", "מיפר", "בקודמין"] ∧
     (context67ap5.drop 14).take 4 = ["ואם", "היו", "תהיה", "לאיש"] ∧
     (words.drop 0).take 4 = ["ולאו", "ממילא", "שמעת", "מינה"] ∧
     (words.drop 6).take 3 = ["דהויה", "קדושין", "משמע"]) ∧
    ((husbandAlone m p && !p) = husbandAlone m p) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases p <;> decide

theorem stronger (f : Bool) :
    ((context67bp3.drop 0).take 4 = ["אימא", "אב", "לחודיה", "מיפר"] ∧
     (words.drop 13).take 3 = ["וארוס", "לחודיה", "מיפר"] ∧
     (words.drop 41).take 4 = ["שלא", "במקום", "אב", "מיבעיא"]) ∧
    (independently false f = true ∧ (independently true f ≠ independently false f ↔ f = false)) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem earlier (f : Bool) :
    ((words.drop 53).take 5 = ["לומר", "שאין", "הבעל", "מיפר", "בקודמין"] ∧
     (words.drop 58).take 4 = ["ומיניה", "ארוס", "מיפר", "בקודמין"] ∧
     (words.drop 64).take 3 = ["משום", "שותפותיה", "דאב"]) ∧
    (joint f true true ≠ husbandAlone true true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.TestingTheSoleAuthorityReading
