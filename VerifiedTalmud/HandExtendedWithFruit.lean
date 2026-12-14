import VerifiedTalmud.Catalog
/-! 3b:4–6. The flags say the hand is treated like a karmelit and that it is held below ten handbreadths. Abaye asks whether the Rabbis penalized him by treating his hand like a karmelit; the first suggestion makes the baraitot differ on that. One baraita speaks of a hand below ten handbreadths and the other above ten. -/
namespace Talmud.HandExtendedWithFruit
open Catalog

def paragraph4 : List String := ["בעי", "אביי", "ידו", "של", "אדם", "מהו", "שתעשה", "ככרמלי'", "מי", "קנסוה", "רבנן", "לאהדורי", "לגביה", "או", "לא"]
def paragraph5 : List String := ["ת\"ש", "היתה", "ידו", "מלאה", "פירות", "והוציאה", "לחוץ", "תני", "חדא", "אסור", "להחזירה", "ותני", "אידך", "מותר", "להחזירה", "מאי", "לאו", "בהא", "קמיפלגי", "דמר", "סבר", "ככרמלי'", "דמיא", "ומ\"ס", "לאו", "ככרמלית", "דמיא"]
def paragraph6 : List String := ["לא", "דכ\"ע", "ככרמלית", "דמיא", "ולא", "קשיא", "כאן", "למטה", "מעשרה", "כאן", "למעלה", "מעשרה"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev mayReturn (likeKarmelit belowTen : Bool) : Bool := !(likeKarmelit && belowTen)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 3 = ["בעי", "אביי", "ידו"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     (words.drop 22).take 8 = ["תני", "חדא", "אסור", "להחזירה", "ותני", "אידך", "מותר", "להחזירה"]) ∧
    (mayReturn true true = false ∧ mayReturn false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     (words.drop 48).take 6 = ["כאן", "למטה", "מעשרה", "כאן", "למעלה", "מעשרה"]) ∧
    (mayReturn true false = true ∧ mayReturn true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HandExtendedWithFruit
