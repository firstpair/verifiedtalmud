import VerifiedTalmud.Catalog
/-! 43a:4–5. The first flag marks a loss by accident, as against theft or loss. He is like a paid bailee because he may profit from the coins, so he is liable except for accidents. -/
namespace Talmud.MoneychangerAndAccidents
open Catalog

def paragraph4 : List String := ["מותרין", "ישתמש", "בהן", "כו':", "אמר", "רב", "הונא", "ואפילו", "נאנסו", "והא", "אבדו", "קתני", "כדרבה", "דאמר", "רבה", "נגנבו", "בלסטין", "מזויין", "אבדו", "שטבעה", "ספינתו", "בים"]
def paragraph5 : List String := ["ורב", "נחמן", "אמר", "נאנסו", "לא", "אמר", "ליה", "רבא", "לר\"נ", "לדידך", "דאמרת", "נאנסו", "לא", "אלמא", "לא", "הוי", "שואל", "עלייהו", "אי", "שואל", "לא", "הוי", "שומר", "שכר", "נמי", "לא", "הוי", "א\"ל", "בהא", "מודינא", "לך", "דהואיל", "ונהנה", "מהנה", "בההוא", "הנאה", "דאי", "מיתרמי", "ליה", "זבינא", "דאית", "בה", "רווחא", "זבן", "בהו", "הוי", "עלייהו", "שומר", "שכר"]

def words : List String := paragraph4 ++ paragraph5
abbrev liable (accident followsHuna : Bool) := !accident || followsHuna

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 4).take 5 = ["אמר", "רב", "הונא", "ואפילו", "נאנסו"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 12).take 3 = ["כדרבה", "דאמר", "רבה"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 22).take 5 = ["ורב", "נחמן", "אמר", "נאנסו", "לא"]) else
  if p = «rava» then decide ((words.drop 27).take 3 = ["אמר", "ליה", "רבא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rava» = true ∧
     (words.drop 7).take 2 = ["ואפילו", "נאנסו"]) ∧
    (liable a true = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rava» = true ∧
     (words.drop 67).take 4 = ["הוי", "עלייהו", "שומר", "שכר"]) ∧
    (liable a false = true ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.MoneychangerAndAccidents
