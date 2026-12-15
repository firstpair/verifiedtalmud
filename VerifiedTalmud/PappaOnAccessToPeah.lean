import VerifiedTalmud.Catalog
/-! 10b:1. Compare public ground and the owner’s field with the same distance condition. The three coordinates represent walking, collecting peah and treating the field as one’s own courtyard. -/
namespace Talmud.PappaOnAccessToPeah
open Catalog

def words : List String := ["רב", "פפא", "אמר", "כי", "תקינו", "ליה", "רבנן", "ארבע", "אמות", "בעלמא", "בשדה", "דבעל", "הבית", "לא", "תקינו", "ליה", "רבנן", "ואע\"ג", "דזכה", "ליה", "רחמנא", "בגוה", "כי", "זכה", "ליה", "רחמנא", "להלוכי", "בה", "ולנקוטי", "פיאה", "למיהוי", "חצירו", "לא", "זכה", "ליה", "רחמנא"]

abbrev fourCubits (publicGround nearby : Bool) := publicGround && nearby
abbrev access (peah : Bool) := (peah, peah, false)

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 0).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 7).take 3 = ["ארבע", "אמות", "בעלמא"] ∧
     (words.drop 10).take 7 = ["בשדה", "דבעל", "הבית", "לא", "תקינו", "ליה", "רבנן"]) ∧
    (fourCubits true b = b ∧ fourCubits false b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence  :
    (inPassage «rav-pappa» = true ∧
     (words.drop 26).take 10 = ["להלוכי", "בה", "ולנקוטי", "פיאה", "למיהוי", "חצירו", "לא", "זכה", "ליה", "רחמנא"]) ∧
    (access true = (true,true,false)) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PappaOnAccessToPeah
