import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.WitnessChallenge
open Catalog

/- SOURCE: Sanhedrin 32b:11–12.
MODELING: Compare Ulla’s concern and Yehuda’s willingness to accept silence. Distinguish predicted effect from a further procedural bar. -/

def objection (p : Person) (challenged : Prop) (silent : Prop) := p=«ulla» ∧ (challenged → silent)

def proposal (p : Person) (challenged : Prop) (admissible : Prop) := p=«rav-yehudah-b-yechezkel» ∧ challenged ∧ admissible

def attribution12 : List String := ["א\"ל", "עולא", "והא", "חסמינן", "להו", "וליחסמו", "מי", "לא", "תניא", "רבי", "שמעון", "בן", "אליעזר", "אומר", "מסיעין", "את", "העדים", "ממקום", "למקום", "כדי", "שתיטרף", "דעתן", "ויחזרו", "בהן"]

def participant (p : Person) : Bool :=
  if p = «rabbi-shimon-b-elazar» then decide ((attribution12.drop 9).take 4 = ["רבי", "שמעון", "בן", "אליעזר"]) else
  false

theorem incompatibilityPremise (challenged : Prop) (silent : Prop) (admissible : Prop) : (participant «rabbi-shimon-b-elazar» = true) ∧
    (objection «ulla» challenged silent → proposal «rav-yehudah-b-yechezkel» challenged admissible → ¬(silent → ¬admissible)) := by
  refine ⟨by decide, ?_⟩
  unfold objection proposal at *
  grind

theorem independentPrediction (challenged : Prop) (silent : Prop) : (participant «rabbi-shimon-b-elazar» = true) ∧
    (objection «ulla» challenged silent → challenged → proposal «rav-yehudah-b-yechezkel» challenged True ∧ ¬proposal «rav-yehudah-b-yechezkel» challenged False) := by
  refine ⟨by decide, ?_⟩
  unfold objection proposal at *
  grind

end Talmud.WitnessChallenge
