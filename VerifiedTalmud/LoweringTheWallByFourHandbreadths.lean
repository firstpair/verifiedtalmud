import VerifiedTalmud.Catalog
/-! 77a:12–13. The inputs are the width of the lowered part and of the whole wall, in handbreadths. If the lowered part is four wide the whole wall may be used; otherwise only the part opposite it. Ravina speaks of one who removed a course of stones from the top over less than four handbreadths; then only that stretch is usable. -/
namespace Talmud.LoweringTheWallByFourHandbreadths
open Catalog

def paragraph12 : List String := ["בא", "למעטו", "אם", "יש", "במיעוטו", "ארבעה", "מותר", "להשתמש", "בכל", "הכותל", "כולו", "ואם", "לאו", "אין", "משתמש", "אלא", "כנגד", "המיעוט"]
def paragraph13 : List String := ["מה", "נפשך", "אי", "אהני", "מעוטא", "בכוליה", "כותל", "לישתמש", "אי", "לא", "אהני", "אפילו", "כנגד", "המיעוט", "נמי", "לא", "אמר", "רבינא", "כגון", "שעקר", "חוליא", "מראשו"]

def words : List String := paragraph12 ++ paragraph13
abbrev usableWidth (loweredWidth wallWidth : Nat) : Nat := if 4 ≤ loweredWidth then wallWidth else loweredWidth

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 34).take 2 = ["אמר", "רבינא"]) else
  false

theorem textualCase  :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 2).take 8 = ["אם", "יש", "במיעוטו", "ארבעה", "מותר", "להשתמש", "בכל", "הכותל"]) ∧
    (usableWidth 4 20 = 20 ∧ usableWidth 3 20 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 36).take 4 = ["כגון", "שעקר", "חוליא", "מראשו"]) ∧
    (usableWidth 2 20 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LoweringTheWallByFourHandbreadths
