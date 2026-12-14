import VerifiedTalmud.Catalog
/-! 55a:4. The first flag says the term is “tevua of the field”, the second that the crop is one of the five grains. Plain tevua is grain only; tevua of the field covers every crop of the field. II Chronicles 31:5 speaks of “all the tevua of the field”, which includes crops other than grain; by Rava’s distinction that says nothing about plain tevua. -/
namespace Talmud.TevuaAndTevuaOfTheField
open Catalog

def words : List String := ["מתיב", "רב", "יוסף", "וכפרוץ", "הדבר", "הרבו", "בני", "ישראל", "כו'", "אמר", "רבא", "תבואה", "לחוד", "תבואת", "שדה", "לחוד"]

abbrev covers (ofTheField isGrain : Bool) : Bool := isGrain || ofTheField

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 0).take 3 = ["מתיב", "רב", "יוסף"]) else
  if p = «rava» then decide ((words.drop 9).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase (f g : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rava» = true ∧
     (words.drop 9).take 7 = ["אמר", "רבא", "תבואה", "לחוד", "תבואת", "שדה", "לחוד"]) ∧
    (covers f g = false ↔ f = false ∧ g = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases g <;> decide

theorem consequence  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rava» = true ∧
     (words.drop 0).take 8 = ["מתיב", "רב", "יוסף", "וכפרוץ", "הדבר", "הרבו", "בני", "ישראל"]) ∧
    (covers true false = true ∧ covers false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TevuaAndTevuaOfTheField
