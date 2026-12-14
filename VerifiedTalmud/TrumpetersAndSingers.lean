import VerifiedTalmud.Catalog
/-! 11b:1. The flags record the participation of each group. The source is offered for song as a matter of voice. -/
namespace Talmud.TrumpetersAndSingers
open Catalog

def words : List String := ["על", "עסקי", "קול", "רב", "אשי", "אמר", "מהכא", "(דה\"ב", "ה,", "יג)", "ויהי", "כאחד", "למחצצרים", "ולמשוררים", "להשמיע", "קול", "אחד"]

abbrev oneVoice (trumpeters singers : Bool) := trumpeters && singers

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 4).take 1 = ["אשי"]) else
  false

theorem textualCase (t s : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 10).take 7 = ["ויהי", "כאחד", "למחצצרים", "ולמשוררים", "להשמיע", "קול", "אחד"]) ∧
    (oneVoice t s = true ↔ t = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases s <;> decide

theorem consequence (t s : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 0).take 3 = ["על", "עסקי", "קול"]) ∧
    (oneVoice t false = false ∧ oneVoice false s = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases s <;> decide

end Talmud.TrumpetersAndSingers
