import VerifiedTalmud.Catalog
/-! 143b:1–2. Count tenths of an ephah. Use the aligned explanation of the sixty-unit vessel limit, with the larger vessel first. Apply the answer’s intention to maximize a single offering only to this case. -/
namespace Talmud.EqualVesselsAndTheLargestOffering
open Catalog

def paragraph1 : List String := ["ואם", "הביא", "חמשים", "בכלי", "אחד", "וחמשים", "בכלי", "אחד", "יצא", "אם", "הביא", "אין", "לכתחלה", "לא", "ואי", "סלקא", "דעתך", "כל", "כי", "האי", "גוונא", "פלגא", "ופלגא", "הוא", "אפילו", "לכתחלה", "נמי"]
def paragraph2 : List String := ["הכי", "השתא", "התם", "אנן", "סהדי", "דהאי", "גברא", "מעיקרא", "לקרבן", "גדול", "קא", "מכוין", "והאי", "דקאמר", "בשני", "כלים", "דידע", "דלא", "אפשר", "לאתויי", "בכלי", "אחד", "כמה", "דאפשר", "לאיתויי", "מייתינן"]

def words : List String := paragraph1 ++ paragraph2
abbrev valid (x y : Nat) := x + y = 100 ∧ x ≤ 60 ∧ y ≤ 60
abbrev preferred (x y : Nat) := valid x y ∧ x = 60

theorem textualCase  :
    ((words.drop 0).take 9 = ["ואם", "הביא", "חמשים", "בכלי", "אחד", "וחמשים", "בכלי", "אחד", "יצא"] ∧
     (words.drop 9).take 5 = ["אם", "הביא", "אין", "לכתחלה", "לא"]) ∧
    (valid 50 50 ∧ ¬ preferred 50 50) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (x y : Nat) :
    ((words.drop 34).take 5 = ["מעיקרא", "לקרבן", "גדול", "קא", "מכוין"] ∧
     (words.drop 49).take 4 = ["כמה", "דאפשר", "לאיתויי", "מייתינן"]) ∧
    (preferred x y ↔ x = 60 ∧ y = 40) := by
  refine ⟨by decide, ?_⟩
  unfold preferred valid; omega

end Talmud.EqualVesselsAndTheLargestOffering
