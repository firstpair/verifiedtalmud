import VerifiedTalmud.Catalog
/-! 31a:14. The flag says whether expressed in terms of eating. Eating and burning terms are separate. -/
namespace Talmud.BurningAndEatingApart
open Catalog

def words : List String := ["אי", "דאפקה", "בלשון", "אכילה", "ה\"נ", "הכא", "במאי", "עסקינן", "דאפקה", "בלשון", "הקטרה", "דלשון", "אכילה", "לחוד", "ולשון", "הקטרה", "לחוד"]

abbrev joins2802 (eatingTerms : Bool) : Bool := eatingTerms

theorem textualCase  :
    ((words.drop 0).take 5 = ["אי", "דאפקה", "בלשון", "אכילה", "ה\"נ"]) ∧
    (joins2802 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 6 = ["דלשון", "אכילה", "לחוד", "ולשון", "הקטרה", "לחוד"]) ∧
    (joins2802 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BurningAndEatingApart
