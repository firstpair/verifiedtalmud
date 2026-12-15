import VerifiedTalmud.Catalog
/-! 120b:9. The Gemara takes for granted that dissolution of vows is performed by three laymen and asks where Beit Shammai derive it. The number counts the laymen sitting together. Beit Shammai do not accept the verbal analogy of “this is the matter”, so they derive it from the baraita on “And Moses declared the appointed seasons”, expounded by Rabbi Yosei HaGelili. The flag marks acceptance of the verbal analogy. -/
namespace Talmud.BeitShammaiWithoutTheAnalogy
open Catalog

def words : List String := ["ולבית", "שמאי", "דלית", "להו", "גזרה", "שוה", "הפרת", "נדרים", "בשלשה", "הדיוטות", "מנא", "להו", "נפקא", "להו", "מדתניא", "(ויקרא", "טז,", "א)", "וידבר", "משה", "את", "מועדי", "ה'", "אל", "בני", "ישראל", "ר'", "יוסי", "הגלילי", "אומר"]

abbrev panelValid (laymen : Nat) : Bool := laymen ≥ 3
abbrev sourceOf (acceptsAnalogy : Bool) : String := if acceptsAnalogy then "this is the matter" else "Moses declared the festivals"

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-hagelili» then decide ((words.drop 27).take 2 = ["יוסי", "הגלילי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 6).take 4 = ["הפרת", "נדרים", "בשלשה", "הדיוטות"]) ∧
    (panelValid 3 = true ∧ panelValid 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 2).take 4 = ["דלית", "להו", "גזרה", "שוה"]) ∧
    (sourceOf false = "Moses declared the festivals" ∧ sourceOf true = "this is the matter") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BeitShammaiWithoutTheAnalogy
