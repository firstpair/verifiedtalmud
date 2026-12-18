import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.SuspensionReversal
open Catalog

/- SOURCE: Menachot 30b:4–5.
MODELING: Rav rules for suspension. Compare transmitting this by wording with naming the first authority when the assignments can be reversed. Choice means the received instruction is suspension. -/

def explicitRule (p : Person) (choice : Prop) := p=rav ∧ choice

def byName (firstSuspends : Prop) (swapped : Prop) (choice : Prop) := choice ↔ ¬(firstSuspends ↔ swapped)

def attribution4 : List String := ["איתמר", "רב", "חננאל", "אמר", "רב", "הלכה", "תולין", "את", "השם", "רבה", "בר", "בר", "חנה", "א\"ר", "יצחק", "בר", "שמואל", "הלכה", "מוחק", "וכותב"]

def participant (p : Person) : Bool :=
  if p = «rav-chananel» then decide ((attribution4.drop 1).take 2 = ["רב", "חננאל"]) else
  if p = «rabbah-bar-bar-chanah» then decide ((attribution4.drop 9).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  if p = «rabbi-yitzhak-bar-shmuel-menachot» then decide ((attribution4.drop 14).take 3 = ["יצחק", "בר", "שמואל"]) else
  false

theorem attributionFragility (firstSuspends : Prop) (swapped : Prop) (choice : Prop) : (participant «rav-chananel» = true ∧
     participant «rabbah-bar-bar-chanah» = true ∧
     participant «rabbi-yitzhak-bar-shmuel-menachot» = true) ∧
    (explicitRule rav choice → (byName firstSuspends swapped choice ↔ ¬(firstSuspends ↔ swapped))) := by
  refine ⟨by decide, ?_⟩
  unfold explicitRule byName at *
  grind

theorem noInvariantName (firstSuspends : Prop) (choice : Prop) : (participant «rav-chananel» = true ∧
     participant «rabbah-bar-bar-chanah» = true ∧
     participant «rabbi-yitzhak-bar-shmuel-menachot» = true) ∧
    (¬(byName firstSuspends False choice ∧ byName firstSuspends True choice)) := by
  refine ⟨by decide, ?_⟩
  unfold byName at *
  grind

end Talmud.SuspensionReversal
