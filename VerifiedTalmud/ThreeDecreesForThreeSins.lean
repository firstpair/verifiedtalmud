import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 9b:9–11. Three decrees (Zion plowed as a field, Jerusalem heaps, the Temple Mount a forest) for their three sins. Group 0 is the princes of Israel, 1 the people. The verse about stabbing with the tongue speaks of the princes only. -/
namespace Talmud.ThreeDecreesForThreeSins
open Catalog

def paragraph9 : List String := ["רשעים", "היו", "אלא", "שתלו", "בטחונם", "בהקב\"ה", "אתאן", "למקדש", "ראשון", "דכתיב", "(מיכה", "ג,", "יא)", "ראשיה", "בשוחד", "ישפוטו", "וכהניה", "במחיר", "יורו", "ונביאיה", "בכסף", "יקסומו", "ועל", "ה'", "ישענו", "לאמר", "הלא", "ה'", "בקרבנו", "לא", "תבוא", "עלינו", "רעה", "לפיכך", "הביא", "עליהן", "הקב\"ה", "ג'", "גזרות", "כנגד", "ג'", "עבירות", "שבידם", "שנאמר", "(מיכה", "ג,", "יב)", "לכן", "בגללכם", "ציון", "שדה", "תחרש", "וירושלים", "עיין", "תהיה", "והר", "הבית", "לבמות", "יער"]
def paragraph10 : List String := ["ובמקדש", "ראשון", "לא", "הוה", "ביה", "שנאת", "חנם", "והכתיב", "(יחזקאל", "כא,", "יז)", "מגורי", "אל", "חרב", "היו", "את", "עמי", "לכן", "ספוק", "אל", "ירך", "וא\"ר", "(אליעזר)", "אלו", "בני", "אדם", "שאוכלין", "ושותין", "זה", "עם", "זה", "ודוקרין", "זה", "את", "זה", "בחרבות", "שבלשונם"]
def paragraph11 : List String := ["ההיא", "בנשיאי", "ישראל", "הואי", "דכתיב", "(יחזקאל", "כא,", "יז)", "זעק", "והילל", "בן", "אדם", "כי", "היא", "היתה", "בעמי", "ותניא", "זעק", "והילל", "בן", "אדם", "יכול", "לכל", "תלמוד", "לומר", "היא", "בכל", "נשיאי", "ישראל"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev decrees : Nat := 3
abbrev hatredAmong (group : Nat) : Bool := group == 0


def participant (p : Person) : Bool :=
  if p = «micah» then decide ((paragraph9.drop 10).take 3 = ["(מיכה", "ג,", "יא)"]) else
  if p = «ezekiel» then decide ((paragraph10.drop 8).take 1 = ["(יחזקאל"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((paragraph10.drop 21).take 2 = ["וא\"ר", "(אליעזר)"]) else
  false

theorem textualCase (s : Nat) :
    (participant «micah» = true ∧
     participant «ezekiel» = true ∧
     participant «rabbi-eliezer-b-hyrcanus» = true) ∧
    (((words.drop 49).take 10 = ["ציון", "שדה", "תחרש", "וירושלים", "עיין", "תהיה", "והר", "הבית", "לבמות", "יער"]) ∧
    (s = 3 → decrees = s)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold decrees
  omega

theorem consequence  :
    (participant «micah» = true ∧
     participant «ezekiel» = true ∧
     participant «rabbi-eliezer-b-hyrcanus» = true) ∧
    (((words.drop 96).take 4 = ["ההיא", "בנשיאי", "ישראל", "הואי"]) ∧
    (hatredAmong 0 = true ∧ hatredAmong 1 = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeDecreesForThreeSins
