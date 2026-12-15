import VerifiedTalmud.Catalog
/-! 84b:2–3. It was never valid and is not edible, so breaking its bone is permitted on both views. The flags mark past validity, present edibility and the view that goes by validity. A lamb that was once valid and then became unfit: the view that goes by validity forbids breaking its bone, the view that goes by edibility permits it. -/
namespace Talmud.BoneOfAnImpurePaschalLamb
open Catalog

def paragraph2 : List String := ["רב", "יוסף", "אמר", "כי", "האי", "גוונא", "דכולי", "עלמא", "אין", "בו", "משום", "שבירת", "העצם", "דר'", "לאקולי", "קא", "אתי", "והאי", "הא", "פסול", "הוא"]
def paragraph3 : List String := ["אלא", "היתה", "לו", "שעת", "הכושר", "ונפסל", "איכא", "בינייהו", "למ\"ד", "כשר", "הא", "כשר", "הוא", "למ\"ד", "ראוי", "לאכילה", "הא", "השתא", "לאו", "ראוי", "לאכילה", "הוא"]

def words : List String := paragraph2 ++ paragraph3
abbrev breakingForbidden (onceValid nowEdible byValidity : Bool) : Bool := if byValidity then onceValid else nowEdible

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 0).take 2 = ["רב", "יוסף"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 3).take 10 = ["כי", "האי", "גוונא", "דכולי", "עלמא", "אין", "בו", "משום", "שבירת", "העצם"]) ∧
    (breakingForbidden false false v = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 22).take 7 = ["היתה", "לו", "שעת", "הכושר", "ונפסל", "איכא", "בינייהו"]) ∧
    (breakingForbidden true false true = true ∧ breakingForbidden true false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BoneOfAnImpurePaschalLamb
