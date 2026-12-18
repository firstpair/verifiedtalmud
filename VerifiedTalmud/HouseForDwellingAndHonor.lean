import VerifiedTalmud.Catalog
/-! 11b:1–2. The flags say whether it is for dwelling and for honor. Only places made for honor. -/
namespace Talmud.HouseForDwellingAndHonor
open Catalog

def paragraph1 : List String := ["בית", "שער", "אכסדרה", "ומרפסת", "ת\"ל", "בית", "מה", "בית", "מיוחד", "לדירה", "יצאו", "אלו", "שאין", "מיוחדין", "לדירה"]
def paragraph2 : List String := ["יכול", "שאני", "מרבה", "אף", "בית", "הכסא", "ובית", "הבורסקי", "ובית", "המרחץ", "ובית", "הטבילה", "ת\"ל", "בית", "מה", "בית", "העשוי", "לכבוד", "אף", "כל", "העשוי", "לכבוד", "יצאו", "אלו", "שאין", "עשויין", "לכבוד"]

def words : List String := paragraph1 ++ paragraph2
abbrev mezuza3182 (dwelling honor : Bool) : Bool := dwelling && honor

theorem textualCase  :
    ((words.drop 4).take 6 = ["ת\"ל", "בית", "מה", "בית", "מיוחד", "לדירה"]) ∧
    (mezuza3182 false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 29).take 8 = ["מה", "בית", "העשוי", "לכבוד", "אף", "כל", "העשוי", "לכבוד"]) ∧
    (mezuza3182 true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HouseForDwellingAndHonor
