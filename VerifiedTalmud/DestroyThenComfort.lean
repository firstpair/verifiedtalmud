import VerifiedTalmud.Catalog
/-! 20a:9. The written form, to destroy, matches the beginning; the form that is read, to comfort, matches the end. No: at first the people came to destroy David and in the end to comfort him. -/
namespace Talmud.DestroyThenComfort
open Catalog

def words : List String := ["דרש", "רבא", "מאי", "דכתיב", "(שמואל", "ב", "ג,", "לה)", "ויבא", "כל", "העם", "להברות", "את", "דוד", "כתיב", "להכרות", "וקרינן", "להברות", "בתחלה", "להכרותו", "ולבסוף", "להברותו"]

abbrev fits (firstStage writtenForm : Bool) : Bool := firstStage == writtenForm

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["דרש", "רבא"]) else
  if p = «king-david» then decide ((words.drop 11).take 3 = ["להברות", "את", "דוד"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     inPassage «king-david» = true ∧
     (words.drop 14).take 4 = ["כתיב", "להכרות", "וקרינן", "להברות"]) ∧
    (fits true true = true ∧ fits false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «king-david» = true ∧
     (words.drop 18).take 4 = ["בתחלה", "להכרותו", "ולבסוף", "להברותו"]) ∧
    (fits false true = false ∧ fits true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DestroyThenComfort
