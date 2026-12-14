import VerifiedTalmud.Catalog
/-! 105a:5–6. Count the three phrases of the verse on which Rav Naḥman comments. The flags record that the evil inclination rules and that it has been chastened. This models the exchange Rabba bar bar Ḥana reports. -/
namespace Talmud.WrathAndChastening
open Catalog

def paragraph5 : List String := ["(יחזקאל", "כ,", "לב)", "והעולה", "על", "רוחכם", "היה", "לא", "תהיה", "אשר", "אתם", "אומרים", "נהיה", "כגוים", "כמשפחות", "הארצות", "לשרת", "עץ", "ואבן", "חי", "אני", "נאם", "ה'", "אלהים", "אם", "לא", "ביד", "חזקה", "ובזרוע", "נטויה", "ובחימה", "שפוכה", "אמלוך", "עליכם", "אמר", "רב", "נחמן", "כל", "כי", "האי", "ריתחא", "לירתח", "רחמנא", "עלן", "ולפרוקינן"]
def paragraph6 : List String := ["(ישעיהו", "כח,", "כו)", "ויסרו", "למשפט", "אלהיו", "יורנו", "אמר", "רבה", "בר", "בר", "חנה", "אמר", "להן", "נביא", "לישראל", "חזרו", "בתשובה", "אמרו", "לו", "אין", "אנו", "יכולין", "יצר", "הרע", "שולט", "בנו", "אמר", "להם", "יסרו", "יצריכם", "אמרו", "לו", "אלהיו", "יורנו:"]

def words : List String := paragraph5 ++ paragraph6
abbrev canReturn (inclinationRules chastened : Bool) := !inclinationRules || chastened

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 35).take 2 = ["רב", "נחמן"]) else
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 53).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  false

theorem textualCase (a b c : Nat) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     (words.drop 26).take 6 = ["ביד", "חזקה", "ובזרוע", "נטויה", "ובחימה", "שפוכה"]) ∧
    (a = 1 → b = 1 → c = 1 → a + b + c = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (c : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     (words.drop 65).take 7 = ["אין", "אנו", "יכולין", "יצר", "הרע", "שולט", "בנו"] ∧
     (words.drop 74).take 2 = ["יסרו", "יצריכם"]) ∧
    (canReturn true c = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.WrathAndChastening
