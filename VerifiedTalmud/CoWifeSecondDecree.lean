import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.CoWifeSecondDecree
open Catalog

/- SOURCE: Yevamot 109a:11–12.
MODELING: Target denotes the woman subject to the original restriction as opposed to the rival wife. Model a single chosen procedure. Compare release alone with the alternative reading offered to defend Rav Nahman. -/

def strict (release : Prop) (union : Prop) := release ∧ ¬union

def limited (p : Person) (target : Prop) (release : Prop) (union : Prop) := p=«rav-nachman-b-yaakov» ∧ ¬(release ↔ union) ∧ (target → release)

def attribution11 : List String := ["בעא", "מיניה", "רבא", "מרב", "נחמן", "צרתה", "מהו", "אמר", "ליה", "היא", "גופה", "גזירה", "ואנן", "ניקום", "וניגזור", "גזירה", "לגזירה"]
def attribution12 : List String := ["והא", "תניא", "משום", "רבי", "אלעזר", "אמרו", "היא", "וצרתה", "חולצת", "היא", "וצרתה", "סלקא", "דעתך", "אלא", "לאו", "או", "היא", "או", "צרתה", "חולצת", "לאו", "תרוצי", "קמתרצת", "תריץ", "הכי", "היא", "חולצת", "צרתה", "או", "חולצת", "או", "מתייבמת:"]

def participant (p : Person) : Bool :=
  if p = «rava» then decide ((attribution11.drop 0).take 3 = ["בעא", "מיניה", "רבא"]) else
  if p = «rabbi-elazar-b-shamua» then decide ((attribution12.drop 2).take 3 = ["משום", "רבי", "אלעזר"]) else
  false

theorem exactExtension (target : Prop) (release : Prop) (union : Prop) : (participant «rava» = true ∧
     participant «rabbi-elazar-b-shamua» = true) ∧
    (limited «rav-nachman-b-yaakov» target release union ∧ ¬strict release union ↔ ¬target ∧ union ∧ ¬release) := by
  refine ⟨by decide, ?_⟩
  unfold strict limited at *
  grind

theorem sharedRestriction (target : Prop) (release : Prop) (union : Prop) : (participant «rava» = true ∧
     participant «rabbi-elazar-b-shamua» = true) ∧
    (target → (limited «rav-nachman-b-yaakov» target release union ↔ strict release union)) := by
  refine ⟨by decide, ?_⟩
  unfold strict limited at *
  grind

end Talmud.CoWifeSecondDecree
