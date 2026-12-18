import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ComparativeLearning
open Catalog

/- SOURCE: Nedarim 50b:3–4.
MODELING: Read Joshua’s response as a comparative hypothetical, not a claim that outward appearance precludes learning. Model learned status by a fixed threshold solely to test the objection. -/

def reply (p : Person) (actual : Nat) (counterfactual : Nat) := p=«rabbi-yehoshua-b-hananyah» ∧ actual<counterfactual

def exampleCase (actual : Nat) (threshold : Nat) := threshold≤actual

def attribution3 : List String := ["אמרה", "ליה", "בת", "קיסר", "לרבי", "יהושע", "בן", "חנניה", "תורה", "מפוארה", "בכלי", "מכוער", "א\"ל", "למדי", "מבית", "אבוך", "במה", "מניחין", "יין", "אמרה", "ליה", "במאני", "דפחרא", "אמר", "לה", "כולי", "עלמא", "בפחרא", "ואתון", "במאני", "דפחרא", "אתון", "אחיתון", "במאני", "דכספא", "ודהבא"]

def participant (p : Person) : Bool :=
  if p = «emperors-daughter-taanit» then decide ((attribution3.drop 2).take 2 = ["בת", "קיסר"]) else
  if p = «caesar1» then decide ((attribution3.drop 3).take 1 = ["קיסר"]) else
  false

theorem consistency (actual : Nat) (counterfactual : Nat) (threshold : Nat) : (participant «emperors-daughter-taanit» = true ∧
     participant «caesar1» = true) ∧
    (reply «rabbi-yehoshua-b-hananyah» actual counterfactual → exampleCase actual threshold → threshold<counterfactual) := by
  refine ⟨by decide, ?_⟩
  unfold reply exampleCase at *
  grind

theorem weakExclusion (actual : Nat) (threshold : Nat) : (participant «emperors-daughter-taanit» = true ∧
     participant «caesar1» = true) ∧
    (exampleCase actual threshold → ¬(actual<threshold) ∧ reply «rabbi-yehoshua-b-hananyah» actual (actual+1)) := by
  refine ⟨by decide, ?_⟩
  unfold reply exampleCase at *
  grind

end Talmud.ComparativeLearning
