import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.RepeatedPhrase
open Catalog

/- SOURCE: Yevamot 55b:5–11.
MODELING: Rava asks about three occurrences. In the third case the final reply distinguishes a husband's objection alone from an independently qualifying act. Compare those two models of his stated objection. -/

def repeatedPhrase (p : Person) (objects : Prop) (qualifies : Prop) (alone : Prop) := p=rava ∧ (objects ∧ (alone ∨ qualifies))

def attribution8 : List String := ["דסוטה", "למה", "לי", "לכדתניא", "שכבת", "זרע", "פרט", "לדבר", "אחר", "מאי", "דבר", "אחר", "אמר", "רב", "ששת", "פרט", "לשקינא", "לה", "שלא", "כדרכה", "א\"ל", "רבא", "משכבי", "אשה", "כתיב"]
def attribution9 : List String := ["אלא", "אמר", "רבא", "פרט", "לשקינא", "לה", "דרך", "אברים", "א\"ל", "אביי", "פריצותא", "אסר", "רחמנא"]

def participant (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((attribution8.drop 12).take 3 = ["אמר", "רב", "ששת"]) else
  if p = «abaye» then decide ((attribution9.drop 8).take 2 = ["א\"ל", "אביי"]) else
  false

theorem criterion (objects : Prop) (qualifies : Prop) : (participant «rav-sheshet» = true ∧
     participant «abaye» = true) ∧
    (repeatedPhrase rava objects qualifies True ∧ ¬repeatedPhrase rava objects qualifies False ↔ objects ∧ ¬qualifies) := by
  refine ⟨by decide, ?_⟩
  unfold repeatedPhrase at *
  grind

theorem consequence (objects : Prop) (qualifies : Prop) : (participant «rav-sheshet» = true ∧
     participant «abaye» = true) ∧
    (¬repeatedPhrase rava objects qualifies True ∧ ¬repeatedPhrase rava objects qualifies False ↔ ¬objects) := by
  refine ⟨by decide, ?_⟩
  unfold repeatedPhrase at *
  grind

end Talmud.RepeatedPhrase
