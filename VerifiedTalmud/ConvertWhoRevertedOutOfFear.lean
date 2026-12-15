import VerifiedTalmud.Catalog
/-! 45b:10. A convert who returned to his old ways; status 2 is a heretic, 1 still a Jew. Reverting freely would make him a heretic all the more. He reverted out of fear, so he remains a Jew. -/
namespace Talmud.ConvertWhoRevertedOutOfFear
open Catalog

def words : List String := ["אמר", "רבה", "בר", "שמואל", "בגר", "שחזר", "לסורו", "לסורו", "כ\"ש", "דהוי", "ליה", "מין", "אמר", "רב", "אשי", "שחוזר", "לסורו", "משום", "יראה"]

abbrev status (reverted outOfFear : Bool) : Nat := if reverted && !outOfFear then 2 else 1

def inPassage (p : Person) : Bool :=
  if p = «rabbah-bar-shmuel» then decide ((words.drop 1).take 3 = ["רבה", "בר", "שמואל"]) else
  if p = «rav-ashi» then decide ((words.drop 13).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase  :
    (inPassage «rabbah-bar-shmuel» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 4).take 3 = ["בגר", "שחזר", "לסורו"]) ∧
    (status true false = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbah-bar-shmuel» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 15).take 4 = ["שחוזר", "לסורו", "משום", "יראה"]) ∧
    (status true true = 1 ∧ status false false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ConvertWhoRevertedOutOfFear
