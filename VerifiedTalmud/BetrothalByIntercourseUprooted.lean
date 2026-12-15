import VerifiedTalmud.Catalog
/-! 73a:5–6. Method 0 is betrothal with money, 1 with intercourse. Whoever betroths does so subject to the Sages, who can annul it. For money the Sages declare the money ownerless (mechanism 0); for intercourse they declare it licentious (mechanism 1). Ravina here is the colleague of Rav Ashi, the first Ravina. -/
namespace Talmud.BetrothalByIntercourseUprooted
open Catalog

def paragraph5 : List String := ["אין", "כל", "דמקדש", "אדעתא", "דרבנן", "מקדש", "ואפקעינהו", "רבנן", "לקדושין", "מיניה"]
def paragraph6 : List String := ["א\"ל", "רבינא", "לרב", "אשי", "תינח", "דקדיש", "בכספא", "קדיש", "בביאה", "מאי", "איכא", "למימר", "א\"ל", "שויוה", "רבנן", "לבעילתו", "בעילת", "זנות"]

def words : List String := paragraph5 ++ paragraph6
abbrev voidable (rabbinicGround : Bool) (method : Nat) : Bool := rabbinicGround && method ≤ 1
abbrev mechanism (method : Nat) : Nat := if method == 0 then 0 else 1

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 11).take 1 = ["רבינא"]) else
  if p = «rav-ashi» then decide ((words.drop 13).take 1 = ["אשי"]) else
  false

theorem textualCase  :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 6).take 4 = ["ואפקעינהו", "רבנן", "לקדושין", "מיניה"]) ∧
    (voidable true 0 = true ∧ voidable false 0 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 23).take 5 = ["שויוה", "רבנן", "לבעילתו", "בעילת", "זנות"]) ∧
    (voidable true 1 = true ∧ mechanism 1 = 1 ∧ mechanism 0 = 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BetrothalByIntercourseUprooted
