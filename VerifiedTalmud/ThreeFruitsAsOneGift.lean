import VerifiedTalmud.Catalog
/-! 47a:3–6. Use thirds of a peruta as value units. Compare the collective wording with testing each item separately in the later clause. Under the inference about these items the woman eats what is already hers. Fix the values at delivery. -/
namespace Talmud.ThreeFruitsAsOneGift
open Catalog

def paragraph3 : List String := ["האי", "באלון", "ברמון", "באגוז", "היכי", "דמי", "אילימא", "דאמר", "לה", "או", "באלון", "או", "ברמון", "או", "באגוז", "אם", "יש", "בכולן", "שוה", "פרוטה", "מקודשת", "והא", "או", "קאמר", "ואלא", "באלון", "וברמון", "ובאגוז", "היינו", "בזו", "ובזו", "ובזו", "אלא", "לאו", "דאמר", "לה", "באלו", "הא", "מדקתני", "סיפא", "או", "שאמר", "לה", "התקדשי", "לי", "באלו", "מכלל", "דרישא", "לאו", "באלו", "עסקינן"]
def paragraph4 : List String := ["פירושי", "קא", "מפרש", "התקדשי", "לי", "באלון", "ברמון", "באגוז", "כיצד", "כגון", "דאמר", "לה", "התקדשי", "לי", "באלו"]
def paragraph5 : List String := ["וקתני", "סיפא", "בזו", "נטלתו", "ואכלתו", "אם", "יש", "באחת", "מהם", "שוה", "פרוטה", "מקודשת", "ואם", "לאו", "אינה", "מקודשת"]
def paragraph6 : List String := ["ואילו", "רישא", "לא", "קא", "מפליג", "בין", "אוכלת", "למנחת", "שמע", "מינה", "כל", "היכא", "דאמר", "לה", "באלו", "כי", "קא", "אכלה", "מנפשה", "קא", "אכלה", "שמע", "מינה"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6
abbrev combined (a b c : Nat) := 3 ≤ a+b+c
abbrev separate (a b c : Nat) := 3 ≤ a ∨ 3 ≤ b ∨ 3 ≤ c
abbrev these (a b c : Nat) (_eaten : Bool) := combined a b c

theorem textualCase  :
    ((words.drop 15).take 6 = ["אם", "יש", "בכולן", "שוה", "פרוטה", "מקודשת"] ∧
     (words.drop 60).take 6 = ["כגון", "דאמר", "לה", "התקדשי", "לי", "באלו"] ∧
     (words.drop 71).take 7 = ["אם", "יש", "באחת", "מהם", "שוה", "פרוטה", "מקודשת"]) ∧
    (combined 1 1 1 ∧ ¬ separate 1 1 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b c : Nat) :
    ((words.drop 82).take 8 = ["ואילו", "רישא", "לא", "קא", "מפליג", "בין", "אוכלת", "למנחת"] ∧
     (words.drop 97).take 6 = ["כי", "קא", "אכלה", "מנפשה", "קא", "אכלה"]) ∧
    ((these a b c true ↔ these a b c false) ∧ (separate a b c → these a b c true)) := by
  refine ⟨by decide, ?_⟩
  unfold these separate combined; omega

end Talmud.ThreeFruitsAsOneGift
