import VerifiedTalmud.Catalog
/-! 62a:4–6. The flags mark the stage of bringing from the slaughter area and of handing over for burning. Then the fat is on top; at the waving the breast and thigh are on top. One brings the parts, one waves, one burns, following “in the multitude of people is the king’s glory”. -/
namespace Talmud.ThreePriestsForTheWaving
open Catalog

def paragraph4 : List String := ["אמר", "אביי", "ההוא", "דמייתי", "ליה", "כהן", "מבית", "המטבחיים", "ורמי", "ליה"]
def paragraph5 : List String := ["והכתיב", "(ויקרא", "ט,", "כ)", "וישימו", "את", "החלבים", "על", "החזות", "ההוא", "דיהיב", "ליה", "לכהן", "אחרינא", "ואזיל", "ומקטר", "ליה"]
def paragraph6 : List String := ["והא", "קא", "משמע", "לן", "דבעינן", "שלשה", "כהנים", "משום", "דכתיב", "(משלי", "יד,", "כח)", "ברוב", "עם", "הדרת", "מלך:"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev fatOnTop (bringing handedToBurner : Bool) : Bool := bringing || handedToBurner
abbrev priestsFor (bring wave burn : Bool) : Nat := (if bring then 1 else 0) + (if wave then 1 else 0) + (if burn then 1 else 0)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 2 = ["אמר", "אביי"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     (words.drop 0).take 8 = ["אמר", "אביי", "ההוא", "דמייתי", "ליה", "כהן", "מבית", "המטבחיים"]) ∧
    (fatOnTop true false = true ∧ fatOnTop false true = true ∧ fatOnTop false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     (words.drop 31).take 3 = ["דבעינן", "שלשה", "כהנים"]) ∧
    (priestsFor true true true = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreePriestsForTheWaving
