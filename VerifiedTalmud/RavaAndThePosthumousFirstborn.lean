import VerifiedTalmud.Catalog
/-! 44b:4. In the reported posthumous case, the difference from a double portion is one whole ordinary share. The model keeps all other eligibility requirements fixed. On the posthumous side of the boundary, exclusion from the extra portion strictly reduces the allocation exactly when the ordinary share is positive. -/
namespace Talmud.RavaAndThePosthumousFirstborn
open Catalog

def words : List String := ["בסורא", "מתנו", "הכי", "בפומבדיתא", "מתנו", "הכי", "אמר", "מר", "בריה", "דרב", "יוסף", "משמיה", "דרבא", "בכור", "שנולד", "לאחר", "מיתת", "אביו", "אינו", "נוטל", "פי", "שנים", "מאי", "טעמא", "(דברים", "כ״א:י״ז", ")", "יכיר", "בעינן", "והא", "ליכא"]

abbrev eligible (birth death : Nat) := birth ≤ death
def allotment (share birth death : Nat) := if eligible birth death then 2 * share else share

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 12).take 1 = ["דרבא"]) else
  false

theorem textualCase (s birth death : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 13).take 9 = ["בכור", "שנולד", "לאחר", "מיתת", "אביו", "אינו", "נוטל", "פי", "שנים"] ∧
     (words.drop 27).take 4 = ["יכיר", "בעינן", "והא", "ליכא"]) ∧
    (death < birth → 2 * s - allotment s birth death = s) := by
  refine ⟨by decide, ?_⟩
  unfold allotment eligible
  split <;> omega

theorem consequence (s b d : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 18).take 4 = ["אינו", "נוטל", "פי", "שנים"]) ∧
    (d < b → (allotment s b d < 2*s ↔ 0 < s)) := by
  refine ⟨by decide, ?_⟩
  unfold allotment eligible
  split <;> omega

end Talmud.RavaAndThePosthumousFirstborn
