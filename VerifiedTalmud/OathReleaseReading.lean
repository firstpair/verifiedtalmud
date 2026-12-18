import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.OathReleaseReading
open Catalog

/- SOURCE: Sotah 13a:16.
MODELING: Use Moses’ stated alternative and the narrated response. For the test assume successful removal implies prior revelation. Do not assert the converse of the release condition. -/

def alternative (p : Person) (revealed : Prop) (clear : Prop) := p=«moses» ∧ (¬revealed → clear)

def sequence (revealed : Prop) (carried : Prop) := carried → revealed

def attribution16 : List String := ["רבי", "נתן", "אומר", "בקברניט", "של", "מלכים", "היה", "קבור", "הלך", "משה", "ועמד", "על", "קברניט", "של", "מלכים", "אמר", "יוסף", "הגיע", "עת", "שנשבע", "הקב\"ה", "שאני", "גואל", "אתכם", "והגיעה", "שבועה", "שהשבעת", "את", "ישראל", "אם", "אתה", "מראה", "עצמך", "מוטב", "ואם", "לאו", "הרי", "אנו", "מנוקין", "משבועתך", "באותה", "שעה", "נזדעזע", "ארונו", "של", "יוסף", "נטלו", "משה", "והביאו", "אצלו"]

def participant (p : Person) : Bool :=
  if p = «rabbi-natan-habavli» then decide ((attribution16.drop 0).take 2 = ["רבי", "נתן"]) else
  if p = «joseph» then decide ((attribution16.drop 15).take 2 = ["אמר", "יוסף"]) else
  false

theorem continuingObligation (revealed : Prop) (clear : Prop) : (participant «rabbi-natan-habavli» = true ∧
     participant «joseph» = true) ∧
    (alternative «moses» revealed clear → ¬clear → revealed) := by
  refine ⟨by decide, ?_⟩
  unfold alternative at *
  grind

theorem effectOfDiscovery (revealed : Prop) (carried : Prop) : (participant «rabbi-natan-habavli» = true ∧
     participant «joseph» = true) ∧
    (sequence revealed carried → carried → alternative «moses» revealed True ∧ alternative «moses» revealed False) := by
  refine ⟨by decide, ?_⟩
  unfold alternative sequence at *
  grind

end Talmud.OathReleaseReading
