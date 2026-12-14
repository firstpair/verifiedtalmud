import VerifiedTalmud.Catalog
/-! 29b:1–2. When the bulb has not grown a span; once it has, there is no concern. The flags mark a bulb grown a span and drinking beer afterwards. The concern holds only if one did not drink beer afterwards; with beer there is none. -/
namespace Talmud.OnionLeavesAndBeer
open Catalog

def paragraph1 : List String := ["דלא", "אבציל", "זירתא", "אבל", "אבציל", "זירתא", "לית", "לן", "בה"]
def paragraph2 : List String := ["אמר", "רב", "פפא", "לא", "אמרן", "אלא", "דלא", "אישתי", "שיכרא", "אבל", "אישתי", "שיכרא", "לית", "לן", "בה"]

def words : List String := paragraph1 ++ paragraph2
abbrev dangerous (grownToSpan drankBeer : Bool) : Bool := !grownToSpan && !drankBeer

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 10).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 3).take 6 = ["אבל", "אבציל", "זירתא", "לית", "לן", "בה"]) ∧
    (dangerous true b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence  :
    (inPassage «rav-pappa» = true ∧
     (words.drop 18).take 6 = ["אבל", "אישתי", "שיכרא", "לית", "לן", "בה"]) ∧
    (dangerous false true = false ∧ dangerous false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OnionLeavesAndBeer
