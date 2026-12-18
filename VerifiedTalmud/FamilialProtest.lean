import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.FamilialProtest
open Catalog

/- SOURCE: Sotah 13b:9.
MODELING: Rav’s explanation of Joseph’s designation in his lifetime. Associate the reproach with hearing the expression without protest. -/

def reason (p : Person) (heard : Prop) (protested : Prop) (reproach : Prop) := p=rav ∧ (heard → ¬protested → reproach)

def caseFacts (p : Person) (heard : Prop) (protested : Prop) := p=«joseph» ∧ heard ∧ ¬protested

def attribution9 : List String := ["אמר", "רב", "יהודה", "אמר", "רב", "מפני", "מה", "נקרא", "יוסף", "עצמות", "בחייו", "מפני", "שלא", "מיחה", "בכבוד", "אביו", "דקאמרי", "ליה", "(בראשית", "מד,", "כד)", "עבדך", "אבינו", "ולא", "אמר", "להו", "ולא", "מידי"]

def participant (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((attribution9.drop 1).take 2 = ["רב", "יהודה"]) else
  if p = «jacob» then decide ((attribution9.drop 15).take 1 = ["אביו"]) else
  false

theorem reportEntailsReproach (heard : Prop) (protested : Prop) (reproach : Prop) : (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «jacob» = true) ∧
    (reason rav heard protested reproach → caseFacts «joseph» heard protested → reproach) := by
  refine ⟨by decide, ?_⟩
  unfold reason caseFacts at *
  grind

theorem absenceOfReproach (heard : Prop) (protested : Prop) (reproach : Prop) : (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «jacob» = true) ∧
    (reason rav heard protested reproach → heard → ¬reproach → protested ∧ ¬caseFacts «joseph» heard protested) := by
  refine ⟨by decide, ?_⟩
  unfold reason caseFacts at *
  grind

end Talmud.FamilialProtest
