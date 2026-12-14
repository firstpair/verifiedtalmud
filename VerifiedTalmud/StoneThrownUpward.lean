import VerifiedTalmud.Catalog
/-! 77b:16. Rav Pappa counts the sideways path as the thrower’s force. The flags mark a death and the thrower’s force. If it were his force the stone would go up; on his view the force holds only when the stone did not go sideways, which the flag s marks. -/
namespace Talmud.StoneThrownUpward
open Catalog

def words : List String := ["ואמר", "רב", "פפא", "זרק", "צרור", "למעלה", "והלכה", "לצדדין", "והרגה", "חייב", "אמר", "ליה", "מר", "בר", "רב", "אשי", "לרב", "פפא", "מ\"ט", "משום", "דכחו", "הוא", "אי", "כחו", "תיזיל", "לעיל"]

abbrev liableIf (killed byForce : Bool) := killed && byForce

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 0).take 3 = ["ואמר", "רב", "פפא"]) else
  if p = «mar-b-rav-ashi» then decide ((words.drop 12).take 5 = ["מר", "בר", "רב", "אשי", "לרב"]) else
  false

theorem textualCase (k f : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «mar-b-rav-ashi» = true ∧
     (words.drop 3).take 7 = ["זרק", "צרור", "למעלה", "והלכה", "לצדדין", "והרגה", "חייב"]) ∧
    (liableIf k f = true ↔ (k = true ∧ f = true)) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases f <;> decide

theorem consequence (k s : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «mar-b-rav-ashi» = true ∧
     (words.drop 22).take 4 = ["אי", "כחו", "תיזיל", "לעיל"]) ∧
    (liableIf k (!s) = false ↔ (k = false ∨ s = true)) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases s <;> decide

end Talmud.StoneThrownUpward
