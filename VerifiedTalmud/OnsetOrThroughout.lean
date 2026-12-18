import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.OnsetOrThroughout
open Catalog

/- SOURCE: Keritot 18b:10–11.
MODELING: Take zero as the beginning and length as the first tick outside the day. Test Abaye’s suggestion of an opening instant only against the reply on doubt arising during the day. No inference on separate charges. -/

def opening (p : Person) (moment : Nat) := p=abaye ∧ moment=0

def whole (p : Person) (moment : Nat) (length : Nat) := p=«rabbah-bar-bar-chanah» ∧ moment<length

def attribution10 : List String := ["איכא", "דאמרי", "אמר", "ליה", "רבא", "בר", "חנן", "לאביי", "מה", "אילו", "אכל", "כזית", "חלב", "שחרית", "ביום", "הכיפורים", "וכזית", "חלב", "במנחה", "ביוה\"כ", "הכי", "נמי", "דמיחייב", "שתי", "חטאות"]

def participant (p : Person) : Bool :=
  if p = «rava-b-hanan» then decide ((attribution10.drop 4).take 3 = ["רבא", "בר", "חנן"]) else
  false

theorem lateCounterexample (length : Nat) : (participant «rava-b-hanan» = true) ∧
    (1<length → whole «rabbah-bar-bar-chanah» (length-1) length ∧ ¬opening abaye (length-1)) := by
  refine ⟨by decide, ?_⟩
  unfold opening whole at *
  grind

theorem initialSegment (moment : Nat) (length : Nat) : (participant «rava-b-hanan» = true) ∧
    (opening abaye moment → whole «rabbah-bar-bar-chanah» moment length → ∀ n : Nat, moment<n → n<length → whole «rabbah-bar-bar-chanah» n length ∧ ¬opening abaye n) := by
  refine ⟨by decide, ?_⟩
  unfold opening whole at *
  grind

end Talmud.OnsetOrThroughout
