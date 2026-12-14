import VerifiedTalmud.Catalog
/-! 49a:15. The flags record whether he suspected Joab and whether he saw the sword. The sword was in Joab’s hand, but Amasa did not suspect him. -/
namespace Talmud.AmasaDidNotSuspect
open Catalog

def words : List String := ["(שמואל", "ב", "כ,", "י)", "ועמשא", "לא", "נשמר", "בחרב", "אשר", "ביד", "יואב", "אמר", "רב", "שלא", "חשדו"]

abbrev guarded (suspected swordSeen : Bool) : Bool := suspected && swordSeen

def inPassage (p : Person) : Bool :=
  if p = «amasa» then decide ((words.drop 4).take 3 = ["ועמשא", "לא", "נשמר"]) else
  if p = «yoav» then decide ((words.drop 9).take 2 = ["ביד", "יואב"]) else
  if p = «rav» then decide ((words.drop 11).take 3 = ["אמר", "רב", "שלא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «amasa» = true ∧
     inPassage «yoav» = true ∧
     inPassage «rav» = true ∧
     (words.drop 4).take 7 = ["ועמשא", "לא", "נשמר", "בחרב", "אשר", "ביד", "יואב"]) ∧
    (guarded false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «amasa» = true ∧
     inPassage «yoav» = true ∧
     inPassage «rav» = true ∧
     (words.drop 11).take 4 = ["אמר", "רב", "שלא", "חשדו"]) ∧
    (guarded false true = false ∧ guarded true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AmasaDidNotSuspect
