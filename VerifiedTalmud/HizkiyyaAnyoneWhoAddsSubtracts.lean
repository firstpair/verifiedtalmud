import VerifiedTalmud.Catalog
/-! 29a:34. The flags mark a ban on eating and a ban on touching. Eve’s version forbids touching too, which God did not command, so her addition departs from the command exactly when touching is at issue. Same flags. Without the added touching, Eve’s version and the command coincide. -/
namespace Talmud.HizkiyyaAnyoneWhoAddsSubtracts
open Catalog

def words : List String := ["אמר", "חזקיה", "מניין", "שכל", "המוסיף", "גורע", "שנאמר", "(בראשית", "ג,", "ג)", "אמר", "אלהים", "לא", "תאכלו", "ממנו", "ולא", "תגעו", "בו"]

abbrev evesVersion (eating touching : Bool) : Bool := eating || touching
abbrev godsCommand (eating touching : Bool) : Bool := eating && (touching || !touching)

def inPassage (p : Person) : Bool :=
  if p = «hizkiyah-b-hiyya» then decide ((words.drop 1).take 1 = ["חזקיה"]) else
  false

theorem textualCase (e t : Bool) :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     (words.drop 3).take 3 = ["שכל", "המוסיף", "גורע"]) ∧
    (evesVersion e t ≠ godsCommand e t → t = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases t <;> decide

theorem consequence (e : Bool) :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     (words.drop 12).take 6 = ["לא", "תאכלו", "ממנו", "ולא", "תגעו", "בו"]) ∧
    (evesVersion e false = godsCommand e false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.HizkiyyaAnyoneWhoAddsSubtracts
