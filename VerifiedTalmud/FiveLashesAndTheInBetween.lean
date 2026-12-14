import VerifiedTalmud.Catalog
/-! 38b:8. The flag marks counting the part between the seed and the skin of the grape. The list omits it, so it cannot be complete. Ravina of Parzakya has no catalog entry. Rabbi Eliezer taught no number five at all, so there is no contradiction. -/
namespace Talmud.FiveLashesAndTheInBetween
open Catalog

def words : List String := ["א\"ל", "רבינא", "מפרזקיא", "לרב", "אשי", "והא", "שייר", "דבין", "הביניים", "אלא", "אמר", "רב", "פפא", "לא", "תניא", "מידי", "חמש", "והא"]

abbrev namedLashes (inBetween : Bool) : Nat := if inBetween then 6 else 5

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 3).take 3 = ["לרב", "אשי", "והא"]) else
  if p = «rav-pappa» then decide ((words.drop 10).take 3 = ["אמר", "רב", "פפא"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 5).take 4 = ["והא", "שייר", "דבין", "הביניים"]) ∧
    (namedLashes true = 6 ∧ namedLashes b = (if b then 6 else 5)) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence  :
    (inPassage «rav-ashi» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 13).take 4 = ["לא", "תניא", "מידי", "חמש"]) ∧
    (namedLashes false = 5) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FiveLashesAndTheInBetween
