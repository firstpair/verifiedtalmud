import VerifiedTalmud.Catalog
/-! 13b:8–10. Impure. Shell taken. -/
namespace Talmud.HilkaSplitGrain
open Catalog

def paragraph8 : List String := ["מיתיבי", "חילקא", "טרגיס", "וטיסני", "טמאין", "בכל", "מקום", "בשלמא", "למ\"ד", "חדא", "לתרתי", "לתלת", "ולארבעה", "משום", "הכי", "טמאין", "בכל", "מקום", "דאתכשור", "אלא", "למ\"ד", "כונתא", "אמאי", "טמאין", "בכל", "מקום", "הא", "לא", "איתכשור"]
def paragraph9 : List String := ["כגון", "דמיקלפן", "דאי", "לאו", "דשרא", "להו", "במיא", "לא", "הוה", "מיקלפא", "ואמאי", "קרי", "ליה", "חילקא", "דשקל", "חלקיהו"]
def paragraph10 : List String := ["מיתיבי", "הנודר", "מן", "הדגן", "אסור", "אף", "בפול", "המצרי", "יבש", "ומותר", "בלח", "ומותר", "באורז", "בחילקא", "וטרגיס", "וטיסני", "בשלמא", "למ\"ד", "חדא", "לתרתי", "חדא", "לתלת", "וחדא", "לארבעה", "שפיר", "דנפקו", "להו", "מתורת", "דגן", "אלא", "למ\"ד", "כונתא", "דגן", "מעליא", "הוא", "קשיא"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev impure5030 : Bool := true

theorem textualCase  :
    ((words.drop 1).take 6 = ["חילקא", "טרגיס", "וטיסני", "טמאין", "בכל", "מקום"]) ∧
    (impure5030 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 39).take 6 = ["ואמאי", "קרי", "ליה", "חילקא", "דשקל", "חלקיהו"]) ∧
    (impure5030 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HilkaSplitGrain
