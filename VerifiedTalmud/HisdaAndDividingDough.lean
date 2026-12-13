import VerifiedTalmud.Catalog
/-! 112a:14. Track each share separately. If shares are treated as undivided, an affected share also blocks the other. Divisibility changes the outcome only for the otherwise unaffected share. Swapping the two shares shows that if one is released by separation, the status of the other is unchanged. -/
namespace Talmud.HisdaAndDividingDough
open Catalog

def words : List String := ["אמר", "רב", "חסדא", "בהמה", "חציה", "של", "עיר", "הנדחת", "וחציה", "של", "עיר", "אחרת", "אסורה", "עיסה", "חציה", "של", "עיר", "הנדחת", "וחציה", "של", "עיר", "אחרת", "מותרת", "מאי", "טעמא", "בהמה", "כמאן", "דלא", "פליגא", "דמיא", "עיסה", "כמאן", "דפליגא", "דמיא"]

def blocked (separate ownAffected otherAffected : Bool) := ownAffected || (!separate && otherAffected)

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 1).take 2 = ["רב", "חסדא"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 25).take 5 = ["בהמה", "כמאן", "דלא", "פליגא", "דמיא"] ∧
     (words.drop 30).take 4 = ["עיסה", "כמאן", "דפליגא", "דמיא"]) ∧
    (blocked true a b ≠ blocked false a b ↔ a = false ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 8).take 5 = ["וחציה", "של", "עיר", "אחרת", "אסורה"] ∧
     (words.drop 18).take 5 = ["וחציה", "של", "עיר", "אחרת", "מותרת"]) ∧
    (blocked true a b ≠ blocked false a b → blocked true b a = blocked false b a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.HisdaAndDividingDough
