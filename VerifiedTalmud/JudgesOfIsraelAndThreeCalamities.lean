import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 139a:2–3. The flags mark many troubles befalling a generation and corrupt judges. Every calamity comes because of the judges, so examine them. Three, corresponding to their three transgressions: judging for bribes, teaching for hire and divining for money; Zion plowed, Jerusalem heaps and the Temple Mount a forest. The model counts them. -/
namespace Talmud.JudgesOfIsraelAndThreeCalamities
open Catalog

def paragraph2 : List String := ["תניא", "רבי", "יוסי", "בן", "אלישע", "אומר", "אם", "ראית", "דור", "שצרות", "רבות", "באות", "עליו", "צא", "ובדוק", "בדייני", "ישראל", "שכל", "פורענות", "שבאה", "לעולם", "לא", "באה", "אלא", "בשביל", "דייני", "ישראל", "שנאמר", "(מיכה", "ג,", "ט)", "שמעו", "נא", "זאת", "ראשי", "בית", "יעקב", "וקציני", "בית", "ישראל", "המתעבים", "משפט", "ואת", "כל", "הישרה", "יעקשו", "בונה", "ציון", "בדמים", "וירושלים", "בעולה", "ראשיה", "בשוחד", "ישפוטו", "וכהניה", "במחיר", "יורו", "ונביאיה", "בכסף", "יקסומו", "ועל", "ה'", "ישענו", "וגו'"]
def paragraph3 : List String := ["רשעים", "הן", "אלא", "שתלו", "בטחונם", "במי", "שאמר", "והיה", "העולם", "לפיכך", "מביא", "הקב\"ה", "עליהן", "ג'", "פורעניות", "כנגד", "ג'", "עבירות", "שבידם", "שנאמר", "(מיכה", "ג,", "יב)", "לכן", "בגללכם", "ציון", "שדה", "תחרש", "וירושלים", "עיין", "תהיה", "והר", "הבית", "לבמות", "יער"]

def words : List String := paragraph2 ++ paragraph3
abbrev cause (manyTroubles corruptJudges : Bool) := manyTroubles && corruptJudges
abbrev calamities (bribes hire money : Nat) : Nat := bribes + hire + money

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-elisha» then decide ((words.drop 1).take 4 = ["רבי", "יוסי", "בן", "אלישע"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbi-yose-b-elisha» = true ∧
     (words.drop 13).take 4 = ["צא", "ובדוק", "בדייני", "ישראל"]) ∧
    (cause true true = true ∧ cause t false = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (n : Nat) :
    (inPassage «rabbi-yose-b-elisha» = true ∧
     (words.drop 67).take 6 = ["שתלו", "בטחונם", "במי", "שאמר", "והיה", "העולם"]) ∧
    (calamities 1 1 1 = 3 ∧ calamities 1 1 n = 2 + n) := by
  refine ⟨by decide, ?_⟩
  unfold calamities
  omega

end Talmud.JudgesOfIsraelAndThreeCalamities
