import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.SelfRedemptionOption
open Catalog

/- SOURCE: Gittin 38b:11.
MODELING: Count routes to freedom in the baraita on consecrated property. Rabbi treats self-payment as a sale to the person and adds that route. -/

def ordinary (thirdParty : Prop) (thirdFrees : Prop) := thirdParty ∧ thirdFrees

def extended (p : Person) (thirdParty : Prop) (thirdFrees : Prop) (pays : Prop) := p=rabi ∧ ((thirdParty ∧ thirdFrees) ∨ pays)

def attribution11 : List String := ["אמר", "רבה", "ומותבינן", "אשמעתין", "המקדיש", "נכסיו", "והיו", "בהן", "עבדים", "אין", "הגזברין", "רשאין", "להוציאן", "לחירות", "אבל", "מוכרין", "אותן", "לאחרים", "ואחרים", "מוציאין", "אותן", "לחירות", "רבי", "אומר", "אומר", "אני", "אף", "הוא", "נותן", "דמי", "עצמו", "ויוצא", "מפני", "שהוא", "כמוכרו", "לו", "מתני'", "קא", "רמית", "עליה", "דרב", "רב", "תנא", "הוא", "ופליג"]

def participant (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((attribution11.drop 0).take 2 = ["אמר", "רבה"]) else
  if p = «rav» then decide ((attribution11.drop 40).take 1 = ["דרב"]) else
  false

theorem distinctPath (thirdParty : Prop) (thirdFrees : Prop) (pays : Prop) : (participant «rabbah-b-nachmani» = true ∧
     participant «rav» = true) ∧
    (¬thirdParty → (extended rabi thirdParty thirdFrees pays ↔ pays) ∧ ¬ordinary thirdParty thirdFrees) := by
  refine ⟨by decide, ?_⟩
  unfold ordinary extended at *
  grind

theorem uncompletedSale (thirdParty : Prop) (thirdFrees : Prop) (pays : Prop) : (participant «rabbah-b-nachmani» = true ∧
     participant «rav» = true) ∧
    (thirdParty → ¬thirdFrees → (¬(ordinary thirdParty thirdFrees ↔ extended rabi thirdParty thirdFrees pays) ↔ pays)) := by
  refine ⟨by decide, ?_⟩
  unfold ordinary extended at *
  grind

end Talmud.SelfRedemptionOption
