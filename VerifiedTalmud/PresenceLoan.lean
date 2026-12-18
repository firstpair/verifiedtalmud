import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.PresenceLoan
open Catalog

/- SOURCE: Bava Metzia 95b:6–8.
MODELING: Test Rava’s proposed inference from another place to different work. Keep service at the outset fixed. Model the reply by allowing coordinated work from different locations. -/

def inference (p : Person) (apart same : Prop) := p=rava ∧ (apart → ¬same)

def attribution6 : List String := ["אמר", "רב", "המנונא", "לעולם", "הוא", "חייב", "עד", "שתהא", "פרה", "וחורש", "בה", "חמור", "ומחמר", "אחריה", "ועד", "שיהו", "בעלים", "משעת", "שאילה", "עד", "שעת", "שבורה", "ומתה", "אלמא", "קסבר", "בעליו", "עמו", "אכולה", "מילתא", "משמע"]

def participant (p : Person) : Bool :=
  if p = «rav-hamnuna-unspecified-bavli» then decide ((attribution6.drop 1).take 2 = ["רב", "המנונא"]) else
  false

theorem failCase (a s : Prop) : (participant «rav-hamnuna-unspecified-bavli» = true) ∧
    (¬inference rava a s ↔ a ∧ s) := by
  refine ⟨by decide, ?_⟩
  unfold inference at *
  grind

theorem undetermined : (participant «rav-hamnuna-unspecified-bavli» = true) ∧
    (¬∃ g : Prop → Prop, ∀ s, g True ↔ inference rava True s) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨g,h⟩
  have a:=h True
  have b:=h False
  unfold inference at a b; grind

end Talmud.PresenceLoan
