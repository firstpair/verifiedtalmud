import VerifiedTalmud.Catalog
/-! 50b:8. The speech verb precedes the two tokens identifying Rav Pappa. The Hebrew paragraph ends with his name. The rotation gives the name-first form also found in Zevachim 110b. The parallel concerns attribution grammar alone. -/
namespace Talmud.PappasVerbBeforeTheName
open Catalog

def words : List String := ["אמר", "רב", "פפא"]

abbrev subject := words.drop 1

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 1).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase  :
    (inPassage «rav-pappa» = true ∧
     (words.drop 0).take 3 = ["אמר", "רב", "פפא"]) ∧
    (words.head? = some "אמר" ∧ subject = ["רב","פפא"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-pappa» = true ∧
     (words.drop 1).take 2 = ["רב", "פפא"]) ∧
    (subject ++ words.take 1 = ["רב","פפא","אמר"] ∧ subject ++ words.take 1 ≠ words) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PappasVerbBeforeTheName
