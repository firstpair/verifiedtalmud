import VerifiedTalmud.Catalog
/-! 17a:1–3. At three handbreadths the sukka is unfit; less than three is fit. Four cubits from the wall to the roofing make it unfit; less is a bent wall, and the same holds for the portico and the large sukka. -/
namespace Talmud.RoofingThreeHandbreadthsFromTheWalls
open Catalog

def paragraph1 : List String := ["מתני׳", "הרחיק", "את", "הסיכוך", "מן", "הדפנות", "שלשה", "טפחים", "פסולה"]
def paragraph2 : List String := ["בית", "שנפחת", "וסיכך", "על", "גביו", "אם", "יש", "מן", "הכותל", "לסיכוך", "ארבע", "אמות", "פסולה"]
def paragraph3 : List String := ["וכן", "חצר", "שהיא", "מוקפת", "אכסדרה", "סוכה", "גדולה", "שהקיפוה", "בדבר", "שאין", "מסככין", "בו", "אם", "יש", "תחתיו", "ארבע", "אמות", "פסולה:"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev fitGap (gap : Nat) : Bool := decide (gap < 3)
abbrev fitBent (cubits : Nat) : Bool := decide (cubits < 4)

theorem textualCase  :
    ((words.drop 1).take 7 = ["הרחיק", "את", "הסיכוך", "מן", "הדפנות", "שלשה", "טפחים"]) ∧
    (fitGap 3 = false ∧ fitGap 2 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 14).take 8 = ["אם", "יש", "מן", "הכותל", "לסיכוך", "ארבע", "אמות", "פסולה"]) ∧
    (fitBent 4 = false ∧ fitBent 3 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RoofingThreeHandbreadthsFromTheWalls
