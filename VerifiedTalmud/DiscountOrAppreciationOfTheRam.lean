import VerifiedTalmud.Catalog
/-! 27a:6–7. Use four dinars per sela and take the initial market value to equal the price in the proposed inference. The shepherd’s discount allows an initial value of eight despite a price of four. The current value cannot distinguish these histories. -/
namespace Talmud.DiscountOrAppreciationOfTheRam
open Catalog

def paragraph6 : List String := ["ת\"ש", "המפריש", "שני", "סלעים", "לאשם", "ולקח", "בהן", "שני", "אילים", "לאשם", "היה", "אחד", "מהן", "יפה", "שתי", "סלעים", "יקרב", "לאשמו", "והשני", "ירעה", "עד", "שיסתאב", "וימכר", "ויפלו", "דמיו", "לנדבה"]
def paragraph7 : List String := ["מאי", "לאו", "דזבן", "בארבע", "איל", "ושבח", "דשוי", "תמניא", "ושמע", "מינה", "אדם", "מתכפר", "בשבח", "הקדש", "לא", "הכא", "במאי", "עסקינן", "דאוזיל", "רועה", "גביה"]

def words : List String := paragraph6 ++ paragraph7
abbrev reachesEight (initial gain : Nat) := 8 ≤ initial + gain

theorem textualCase (g : Nat) :
    ((words.drop 10).take 8 = ["היה", "אחד", "מהן", "יפה", "שתי", "סלעים", "יקרב", "לאשמו"] ∧
     (words.drop 26).take 8 = ["מאי", "לאו", "דזבן", "בארבע", "איל", "ושבח", "דשוי", "תמניא"]) ∧
    (reachesEight 4 g ↔ 4 ≤ g) := by
  refine ⟨by decide, ?_⟩
  unfold reachesEight; omega

theorem consequence  :
    ((words.drop 34).take 13 = ["ושמע", "מינה", "אדם", "מתכפר", "בשבח", "הקדש", "לא", "הכא", "במאי", "עסקינן", "דאוזיל", "רועה", "גביה"]) ∧
    (reachesEight 8 0 ∧ reachesEight 4 4 ∧ (8:Nat) + 0 = 4 + 4) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DiscountOrAppreciationOfTheRam
