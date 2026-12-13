import VerifiedTalmud.Catalog
/-! 64a:15–17. Hold the stated fishing purpose fixed. The first explanation allows an additional rescue intention on hearing the child was in danger. The second follows the actual result. They differ only for an actual rescue without prior notice. Compare both three-word rulings directly. The second report switches their order. Removing the conjunction on the second name in each report leaves the same teacher paired with the same two-word ruling. -/
namespace Talmud.RabbahAndRavaOnTheTwoRescueReports
open Catalog

def paragraph15 : List String := ["א\"ל", "לאו", "היינו", "דרבה", "ורבא", "דאיתמר", "שמע", "שטבע", "תינוק", "בים", "ופרש", "מצודה", "להעלות", "דגים", "והעלה", "דגים", "חייב", "להעלות", "דגים", "והעלה", "דגים", "ותינוק", "רבא", "אמר", "חייב", "ורבה", "אמר", "פטור"]
def paragraph16 : List String := ["ועד", "כאן", "רבה", "לא", "קא", "פטר", "אלא", "כיון", "דשמע", "אמרינן", "נמי", "דעתיה", "אתינוק", "אבל", "לא", "שמע", "לא"]
def paragraph17 : List String := ["ואיכא", "דאמרי", "אמר", "ליה", "היינו", "פלוגתייהו", "דרבה", "ורבא", "דאיתמר", "שמע", "שטבע", "תינוק", "בים", "ופרש", "מצודה", "להעלות", "דגים", "והעלה", "דגים", "חייב", "להעלות", "דגים", "והעלה", "תינוק", "ודגים", "רבה", "אמר", "פטור", "ורבא", "אמר", "חייב", "רבה", "אמר", "פטור", "זיל", "בתר", "מעשיו", "ורבא", "אמר", "חייב", "זיל", "בתר", "מחשבתו"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17
def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def exempt (actBased heard rescued : Bool) := rescued && (actBased || heard)

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 70).take 3 = ["רבה", "אמר", "פטור"]) else
  if p = «rava» then decide ((words.drop 22).take 3 = ["רבא", "אמר", "חייב"]) else
  false

theorem textualCase (h r : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rava» = true ∧
     (words.drop 17).take 5 = ["להעלות", "דגים", "והעלה", "דגים", "ותינוק"] ∧
     (words.drop 34).take 3 = ["אלא", "כיון", "דשמע"] ∧
     (words.drop 41).take 4 = ["אבל", "לא", "שמע", "לא"] ∧
     (words.drop 79).take 3 = ["זיל", "בתר", "מעשיו"]) ∧
    (exempt false h r ≠ exempt true h r ↔ r = true ∧ h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases r <;> decide

theorem consequence  :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rava» = true ∧
     (words.drop 22).take 6 = ["רבא", "אמר", "חייב", "ורבה", "אמר", "פטור"] ∧
     (words.drop 70).take 6 = ["רבה", "אמר", "פטור", "ורבא", "אמר", "חייב"]) ∧
    (let a := 22; let b := 70; (words.drop (a+1)).take 2 = (words.drop (b+4)).take 2 ∧ (words.drop (a+4)).take 2 = (words.drop (b+1)).take 2 ∧ letters (words[a]?.getD "") = (letters (words[b+3]?.getD "")).drop 1 ∧ letters (words[b]?.getD "") = (letters (words[a+3]?.getD "")).drop 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RabbahAndRavaOnTheTwoRescueReports
