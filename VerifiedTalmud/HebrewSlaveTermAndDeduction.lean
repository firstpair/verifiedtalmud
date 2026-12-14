import VerifiedTalmud.Catalog
/-! 16a:8–12. Count the years served: he goes free after six years, or earlier at the Jubilee, as the verses cited in the mishna say. Ḥizkiya reads “he shall let her be redeemed” as a deduction: her redemption price shrinks in proportion to the years served out of six. The price of 60 is only an example. -/
namespace Talmud.HebrewSlaveTermAndDeduction
open Catalog

def paragraph8 : List String := ["ורב", "הונא", "האי", "לא", "תצא", "כצאת", "העבדים", "מאי", "דריש", "ביה", "ההוא", "מיבעי", "ליה", "שאינה", "יוצאה", "בראשי", "אברים", "כעבד", "ורב", "חסדא", "א\"כ", "לכתוב", "קרא", "לא", "תצא", "כעבדים", "מאי", "כצאת", "העבדים", "ש\"מ", "תרתי:"]
def paragraph9 : List String := ["וקונה", "את", "עצמו", "בשנים:", "דכתיב", "(שמות", "כא,", "ב)", "שש", "שנים", "יעבד", "ובשביעית", "וגו':"]
def paragraph10 : List String := ["ביובל:", "דכתיב", "(ויקרא", "כה,", "מ)", "עד", "שנת", "היובל", "יעבד", "עמך:"]
def paragraph11 : List String := ["בגרעון", "כסף:", "אמר", "חזקיה", "דאמר", "קרא", "(שמות", "כא,", "ח)", "והפדה", "מלמד", "שמגרע", "פדיונה", "ויוצאה", "תנא", "וקונה", "את", "עצמו", "בכסף", "ובשוה", "כסף", "ובשטר"]
def paragraph12 : List String := ["בשלמא", "כסף", "דכתיב", "(ויקרא", "כה,", "נא)", "מכסף", "מקנתו", "שוה", "כסף", "נמי", "(ויקרא", "כה,", "נא)", "ישיב", "גאולתו", "אמר", "רחמנא", "לרבות", "שוה", "כסף", "ככסף", "אלא", "האי", "שטר", "ה\"ד", "אילימא", "דכתב", "ליה", "שטרא", "אדמיה", "היינו", "כסף"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12
abbrev freed (years : Nat) (jubilee : Bool) : Bool := decide (years ≥ 6) || jubilee
abbrev redemption (price served : Nat) : Nat := price * (6 - served) / 6

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 0).take 3 = ["ורב", "הונא", "האי"]) else
  if p = «rav-chisda» then decide ((words.drop 18).take 2 = ["ורב", "חסדא"]) else
  if p = «hizkiyah-b-hiyya» then decide ((words.drop 56).take 3 = ["אמר", "חזקיה", "דאמר"]) else
  false

theorem textualCase  :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «hizkiyah-b-hiyya» = true ∧
     (words.drop 39).take 3 = ["שש", "שנים", "יעבד"]) ∧
    (freed 6 false = true ∧ freed 5 false = false ∧ freed 2 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «hizkiyah-b-hiyya» = true ∧
     (words.drop 65).take 3 = ["שמגרע", "פדיונה", "ויוצאה"]) ∧
    (redemption 60 2 = 40 ∧ redemption 60 6 = 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HebrewSlaveTermAndDeduction
