import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 60b:8–9. A case came before the Sages and they ruled impure. Place 0 is under the inner woman, 1 under the outer one and 2 between them. The first argument marks the inner woman. -/
namespace Talmud.TwoWomenAtTheHandMill
open Catalog

def paragraph8 : List String := ["דרש", "רב", "חייא", "בר", "רב", "מתנה", "משמיה", "דרב", "הלכה", "כר'", "נחמיה", "אמר", "ליה", "רב", "נחמן", "אבא", "תני", "מעשה", "בא", "לפני", "חכמים", "וטמאום", "ואת", "אמרת", "הלכה", "כרבי", "נחמיה"]
def paragraph9 : List String := ["מאי", "היא", "דתניא", "שתי", "נשים", "שהיו", "טוחנות", "ברחיים", "של", "יד", "ונמצא", "דם", "תחת", "הפנימית", "שתיהן", "טמאות", "תחת", "החיצונה", "החיצונה", "טמאה", "והפנימית", "טהורה", "בינתים", "שתיהן", "טמאות"]

def words : List String := paragraph8 ++ paragraph9
abbrev challenged (ruledLikeNehemya sagesRuledImpure : Bool) := ruledLikeNehemya && sagesRuledImpure
abbrev impure (inner : Bool) (place : Nat) := if place = 1 then !inner else true

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 7).take 1 = ["דרב"]) else
  if p = «rabbi-nehemiyah» then decide ((words.drop 25).take 2 = ["כרבי", "נחמיה"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 13).take 2 = ["רב", "נחמן"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rav-hiyya-b-rav-matna» then decide ((paragraph8.drop 1).take 5 = ["רב", "חייא", "בר", "רב", "מתנה"]) else
  false

theorem textualCase (r s : Bool) :
    (participant «rav-hiyya-b-rav-matna» = true) ∧
    ((inPassage «rav» = true ∧
     inPassage «rabbi-nehemiyah» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 17).take 5 = ["מעשה", "בא", "לפני", "חכמים", "וטמאום"]) ∧
    (challenged r s = true ↔ r = true ∧ s = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases r <;> cases s <;> decide

theorem consequence  :
    (participant «rav-hiyya-b-rav-matna» = true) ∧
    ((inPassage «rav» = true ∧
     inPassage «rabbi-nehemiyah» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 39).take 4 = ["תחת", "הפנימית", "שתיהן", "טמאות"] ∧
     (words.drop 45).take 4 = ["החיצונה", "טמאה", "והפנימית", "טהורה"] ∧
     (words.drop 49).take 3 = ["בינתים", "שתיהן", "טמאות"]) ∧
    (impure true 0 = true ∧ impure false 0 = true ∧ impure true 1 = false ∧ impure false 1 = true ∧ impure true 2 = true ∧ impure false 2 = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoWomenAtTheHandMill
