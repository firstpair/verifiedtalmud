import VerifiedTalmud.Catalog
/-! 31a:3. Let h be half an olive and z an olive in one unit. Rava holds that the earlier half revives. The opposing view treats the case as a mixture of intentions. The arithmetic only records that three halves exceed one olive. -/
namespace Talmud.HalfOliveIntentions
open Catalog

def words : List String := ["איתמר", "חצי", "זית", "חוץ", "לזמנו", "חצי", "זית", "חוץ", "למקומו", "וחצי", "זית", "חוץ", "לזמנו", "אמר", "רבא", "ויקץ", "כישן", "הפיגול", "ורב", "המנונא", "אמר", "עירוב", "מחשבות", "הוי"]

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 14).take 1 = ["רבא"]) else
  false

theorem textualCase (h z a b : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 1).take 12 = ["חצי", "זית", "חוץ", "לזמנו", "חצי", "זית", "חוץ", "למקומו", "וחצי", "זית", "חוץ", "לזמנו"]) ∧
    (h + h = z → a = h → b = h → a + b = z) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (h z : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 21).take 3 = ["עירוב", "מחשבות", "הוי"]) ∧
    (2*z = 2*h + 2*h → z < h + h + h ∨ h = 0) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.HalfOliveIntentions
