import VerifiedTalmud.Catalog
/-! 103a:22–24. Rav Huna cites the mishna on produce: pulling acquires even without measuring, measuring without pulling does not; a clever buyer rents the place. The mishna on Passover teaches, incidentally, that chewed wheat is applied to a wound; on Passover it is forbidden because it leavens. -/
namespace Talmud.SagesLanguageOfWealthAndHealing
open Catalog

def paragraph22 : List String := ["אמר", "רב", "הונא", "לשון", "חכמים", "ברכה", "לשון", "חכמים", "עושר", "לשון", "חכמים", "מרפא", "ברכה", "הא", "דאמרן"]
def paragraph23 : List String := ["עושר", "דתנן", "המוכר", "פירות", "לחבירו", "משך", "ולא", "מדד", "קנה", "מדד", "ולא", "משך", "לא", "קנה", "ואם", "היה", "פקח", "שוכר", "את", "מקומו"]
def paragraph24 : List String := ["מרפא", "דתנן", "לא", "ילעוס", "אדם", "חטין", "ויניח", "על", "גבי", "מכתו", "בפסח", "מפני", "שמחמיצות"]

def words : List String := paragraph22 ++ paragraph23 ++ paragraph24
abbrev acquires (pulled measured : Bool) : Bool := pulled
abbrev mayPutOnWound (pesach chewedWheat : Bool) : Bool := !(pesach && chewedWheat)

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 1).take 2 = ["רב", "הונא"]) else
  false

theorem textualCase  :
    (inPassage «rav-huna» = true ∧
     (words.drop 20).take 9 = ["משך", "ולא", "מדד", "קנה", "מדד", "ולא", "משך", "לא", "קנה"]) ∧
    (acquires true false = true ∧ acquires false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-huna» = true ∧
     (words.drop 37).take 9 = ["לא", "ילעוס", "אדם", "חטין", "ויניח", "על", "גבי", "מכתו", "בפסח"]) ∧
    (mayPutOnWound true true = false ∧ mayPutOnWound false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SagesLanguageOfWealthAndHealing
