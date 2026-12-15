import VerifiedTalmud.Catalog
/-! 41b:7. True for dog fixes the lamb case. Only the cat case varies the size of the birds. Double monetary amounts to retain exact halves. Assume an innocuous animal for unusual damage and ordinary full liability otherwise. -/
namespace Talmud.BabylonianCollectionForUnusualDamage
open Catalog

def words : List String := ["והשתא", "דאמרת", "פלגא", "ניזקא", "קנסא", "האי", "כלבא", "דאכל", "אימרי", "ושונרא", "דאכיל", "תרנגולי", "רברבי", "משונה", "הוא", "ולא", "מגבינן", "בבבל", "אבל", "זוטרי", "אורחיה", "הוא", "ומגבינן"]

abbrev unusual (dog large : Bool) := dog || large
abbrev dueTwice (odd : Bool) (loss : Nat) := if odd then loss else 2*loss
abbrev localTwice (odd : Bool) (loss : Nat) := if odd then 0 else dueTwice odd loss

theorem textualCase (d l : Bool) :
    ((words.drop 5).take 10 = ["האי", "כלבא", "דאכל", "אימרי", "ושונרא", "דאכיל", "תרנגולי", "רברבי", "משונה", "הוא"] ∧
     (words.drop 18).take 5 = ["אבל", "זוטרי", "אורחיה", "הוא", "ומגבינן"]) ∧
    (unusual d l = false ↔ d = false ∧ l = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases l <;> decide

theorem consequence (n : Nat) :
    ((words.drop 2).take 3 = ["פלגא", "ניזקא", "קנסא"] ∧
     (words.drop 15).take 3 = ["ולא", "מגבינן", "בבבל"] ∧
     (words.drop 22).take 1 = ["ומגבינן"]) ∧
    (0 < n → 0 < dueTwice true n ∧ localTwice true n = 0 ∧ localTwice false n = 2 * dueTwice true n) := by
  refine ⟨by decide, ?_⟩
  simp [dueTwice,localTwice]

end Talmud.BabylonianCollectionForUnusualDamage
