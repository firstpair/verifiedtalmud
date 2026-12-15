import VerifiedTalmud.Catalog
/-! 20b:2–4. Both possible readings require the cow’s head and most of its body inside. The vessel is held throughout this comparison. The stricter and narrower readings agree when only the vessel is held. They can therefore agree on the restricted citation while disagreeing in the question. -/
namespace Talmud.HoldingThePailAndTheCow
open Catalog

def paragraph2 : List String := ["גבי", "אדם", "הא", "אמר", "דבעי", "ראשו", "ורובו", "גבי", "פרה", "מי", "בעינן", "לה", "ראשה", "ורובה", "או", "לא"]
def paragraph3 : List String := ["כל", "היכא", "דקא", "נקיט", "מנא", "ולא", "נקיט", "לה", "לא", "תיבעי", "לך", "דבעי", "ראשה", "ורובה", "מלגיו", "כי", "תבעי", "לך", "היכא", "דנקיט", "מנא", "ונקיט", "לה", "מאי"]
def paragraph4 : List String := ["א\"ל", "תניתוה", "ובלבד", "שתהא", "הפרה", "ראשה", "ורובה", "מבפנים", "ושותה", "מאי", "לאו", "דנקיט", "לה", "ונקיט", "מנא", "לא", "דנקיט", "מנא", "ולא", "נקיט", "לה"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev fits (head majority : Bool) := head && majority
abbrev requiresPosition (strict holdingCow : Bool) := strict || !holdingCow

theorem textualCase (s h m : Bool) :
    ((words.drop 18).take 6 = ["דקא", "נקיט", "מנא", "ולא", "נקיט", "לה"] ∧
     (words.drop 27).take 4 = ["דבעי", "ראשה", "ורובה", "מלגיו"]) ∧
    (requiresPosition s false = true ∧ (fits h m = true ↔ h = true ∧ m = true)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases h <;> cases m <;> decide

theorem consequence  :
    ((words.drop 49).take 6 = ["מאי", "לאו", "דנקיט", "לה", "ונקיט", "מנא"] ∧
     (words.drop 55).take 6 = ["לא", "דנקיט", "מנא", "ולא", "נקיט", "לה"]) ∧
    (requiresPosition true false = requiresPosition false false ∧ requiresPosition true true ≠ requiresPosition false true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HoldingThePailAndTheCow
