import VerifiedTalmud.Catalog
/-! 44a:9–10. The first flag marks an item that has permitting factors, the second that they permit it either to a person or to the altar; like peace offerings, any such item carries liability for piggul. Its blood permits its flesh to the altar and its hide to the priests: one of each, two in all. -/
namespace Talmud.PermittingFactorsOfOfferings
open Catalog

def paragraph9 : List String := ["ומאחר", "שסופו", "לרבות", "כל", "דבר", "למה", "נאמר", "שלמים", "מעתה?", "לומר", "לך", "מה", "שלמים", "מיוחדים", "שיש", "להן", "מתירין", "בין", "לאדם", "בין", "למזבח", "אף", "כל", "שיש", "לו", "מתירין", "בין", "לאדם", "בין", "למזבח", "חייבין", "עליהן", "משום", "פיגול."]
def paragraph10 : List String := ["העולה", "דמה", "מתיר", "את", "בשרה", "למזבח", "ועורה", "לכהנים", "עולת", "העוף", "דמה", "מתיר", "את", "בשרה", "למזבח;", "חטאת", "העוף", "דמה", "מתיר", "את", "בשרה", "לכהנים;", "פרים", "הנשרפים", "ושעירים", "הנשרפים", "דמם", "מתיר", "את", "אימוריהן", "ליקרב."]

def words : List String := paragraph9 ++ paragraph10
abbrev pigulApplies (hasPermittingFactor forPersonOrAltar : Bool) := hasPermittingFactor && forPersonOrAltar
abbrev burntOfferingPermits (fleshForAltar hideForPriests : Nat) := fleshForAltar + hideForPriests

theorem textualCase (p : Bool) :
    ((words.drop 21).take 9 = ["אף", "כל", "שיש", "לו", "מתירין", "בין", "לאדם", "בין", "למזבח"]) ∧
    (pigulApplies p true = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (f h : Nat) :
    ((words.drop 34).take 8 = ["העולה", "דמה", "מתיר", "את", "בשרה", "למזבח", "ועורה", "לכהנים"]) ∧
    (f = 1 → h = 1 → burntOfferingPermits f h = 2) := by
  refine ⟨by decide, ?_⟩
  unfold burntOfferingPermits
  omega

end Talmud.PermittingFactorsOfOfferings
