import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.UniformHeightVerdict
open Catalog

/- SOURCE: Eruvin 3a:27.
MODELING: With partially elevated structures, compare Rava’s common permission and the opposite common invalidation in the cited exchange. True represents fitness. -/

def both (p : Person) (sukkah : Prop) (alley : Prop) := p=rava ∧ sukkah ∧ alley

def neither (sukkah : Prop) (alley : Prop) := ¬sukkah ∧ ¬alley

def attribution27 : List String := ["מאי", "הוי", "עלה", "רבה", "בר", "רב", "עולא", "אמר", "זה", "וזה", "פסול", "רבא", "אמר", "זה", "וזה", "כשר"]

def participant (p : Person) : Bool :=
  if p = «rabbah-bar-rav-ulla» then decide ((attribution27.drop 3).take 4 = ["רבה", "בר", "רב", "עולא"]) else
  false

theorem eliminatingSplitCases (sukkah : Prop) (alley : Prop) : (participant «rabbah-bar-rav-ulla» = true) ∧
    (¬(both rava sukkah alley ∨ neither sukkah alley) ↔ ¬(sukkah ↔ alley)) := by
  refine ⟨by decide, ?_⟩
  unfold both neither at *
  grind

theorem diagnosticRuling (sukkah : Prop) (alley : Prop) : (participant «rabbah-bar-rav-ulla» = true) ∧
    ((both rava sukkah alley ∨ neither sukkah alley) → ((both rava sukkah alley ↔ sukkah ∨ alley) ∧ ¬(both rava sukkah alley ∧ neither sukkah alley))) := by
  refine ⟨by decide, ?_⟩
  unfold both neither at *
  grind

end Talmud.UniformHeightVerdict
