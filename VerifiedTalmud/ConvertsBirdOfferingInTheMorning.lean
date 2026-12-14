import VerifiedTalmud.Catalog
/-! 8b:16–17. A convert may not eat until he brings his pair of birds; if he brought one bird in the morning he eats in the evening. The flags mark the first bird and the evening. Codes: 1 burnt offering, 2 peace offering, 3 meal offering. “As you do, so he shall do”: a burnt offering and a peace offering fulfill it, a meal offering and a peace offering do not. -/
namespace Talmud.ConvertsBirdOfferingInTheMorning
open Catalog

def paragraph16 : List String := ["תנו", "רבנן", "גר", "מעוכב", "לאכול", "בקדשים", "עד", "שיביא", "קינו", "הביא", "פרידה", "אחת", "שחרית", "אוכל", "בקדשים", "לערב", "כל", "הקינין", "שבתורה", "אחד", "חטאת", "ואחד", "עולה", "כאן", "שתיהן", "עולות"]
def paragraph17 : List String := ["הביא", "חובתו", "מן", "הבהמה", "יצא", "עולה", "ושלמים", "יצא", "מנחה", "ושלמים", "לא", "יצא", "לא", "אמרו", "קן", "אלא", "להקל"]

def words : List String := paragraph16 ++ paragraph17
abbrev eatsHoly (firstBird evening : Bool) := firstBird && evening
abbrev fulfills (first second : Nat) : Bool := first == 1 && second == 2

theorem textualCase (b e : Bool) :
    ((words.drop 9).take 7 = ["הביא", "פרידה", "אחת", "שחרית", "אוכל", "בקדשים", "לערב"]) ∧
    (eatsHoly b e = true ↔ b = true ∧ e = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases e <;> decide

theorem consequence  :
    ((words.drop 31).take 7 = ["עולה", "ושלמים", "יצא", "מנחה", "ושלמים", "לא", "יצא"]) ∧
    (fulfills 1 2 = true ∧ fulfills 3 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ConvertsBirdOfferingInTheMorning
