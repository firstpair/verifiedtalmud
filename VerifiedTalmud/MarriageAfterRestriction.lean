import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.MarriageAfterRestriction
open Catalog

/- SOURCE: Yevamot 25b:13–14.
MODELING: Rav Ashi invokes the distinction between an initial restriction and forced separation after marriage. Test a proposed transfer between the two. -/

def decision (p : Person) (married : Prop) (separate : Prop) := p=«rav-ashi» ∧ (married → ¬separate)

def transfer (initiallyBarred : Prop) (married : Prop) (separate : Prop) := initiallyBarred ∧ married → separate

def attribution13 : List String := ["איבעיא", "להו", "כנס", "מהו", "שיוציא", "רב", "כהנא", "אמר", "כנס", "מוציא", "רב", "אשי", "אמר", "כנס", "אינו", "מוציא", "תני", "להו", "רב", "זוטי", "דבי", "רב", "פפי", "כדברי", "האומר", "כנס", "אינו", "מוציא"]

def participant (p : Person) : Bool :=
  if p = «rav-kahana-unspecified-bavli» then decide ((attribution13.drop 5).take 2 = ["רב", "כהנא"]) else
  if p = «zutei-of-the-school-of-rav-pappi» then decide ((attribution13.drop 18).take 5 = ["רב", "זוטי", "דבי", "רב", "פפי"]) else
  if p = «rav-pappi» then decide ((attribution13.drop 20).take 3 = ["דבי", "רב", "פפי"]) else
  false

theorem counterexampleRequirement (initiallyBarred : Prop) (married : Prop) (separate : Prop) : (participant «rav-kahana-unspecified-bavli» = true ∧
     participant «zutei-of-the-school-of-rav-pappi» = true ∧
     participant «rav-pappi» = true) ∧
    (decision «rav-ashi» married separate → (¬transfer initiallyBarred married separate ↔ initiallyBarred ∧ married)) := by
  refine ⟨by decide, ?_⟩
  unfold decision transfer at *
  grind

theorem beforeMarriage (initiallyBarred : Prop) (married : Prop) (separate : Prop) : (participant «rav-kahana-unspecified-bavli» = true ∧
     participant «zutei-of-the-school-of-rav-pappi» = true ∧
     participant «rav-pappi» = true) ∧
    (¬married → decision «rav-ashi» married separate ∧ transfer initiallyBarred married separate) := by
  refine ⟨by decide, ?_⟩
  unfold decision transfer at *
  grind

end Talmud.MarriageAfterRestriction
