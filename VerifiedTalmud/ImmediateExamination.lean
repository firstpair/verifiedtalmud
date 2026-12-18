import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ImmediateExamination
open Catalog

/- SOURCE: Niddah 12a:2–3.
MODELING: Translate Huna's comparison into an immediate transition with no waiting time. A full examination has positive duration by hypothesis. -/

def interval (p : Person) (start : Nat) (finish : Nat) (boundary : Nat) := p=«rav-huna» ∧ boundary=start ∧ start<finish

def attribution2 : List String := ["בעא", "מיניה", "רבי", "אבא", "מרב", "הונא", "אשה", "מהו", "שתבדוק", "עצמה", "כשיעור", "וסת", "כדי", "לחייב", "בעלה", "חטאת"]

def participant (p : Person) : Bool :=
  if p = «rabbi-abba» then decide ((attribution2.drop 2).take 2 = ["רבי", "אבא"]) else
  false

theorem noCompletion (start : Nat) (finish : Nat) (boundary : Nat) : (participant «rabbi-abba» = true) ∧
    (interval «rav-huna» start finish boundary → ¬finish≤boundary) := by
  refine ⟨by decide, ?_⟩
  unfold interval at *
  grind

theorem necessaryExtension (start : Nat) (finish : Nat) (boundary : Nat) : (participant «rabbi-abba» = true) ∧
    (interval «rav-huna» start finish boundary → ∀ n : Nat, finish≤boundary+n → 0<n ∧ finish-start≤n) := by
  refine ⟨by decide, ?_⟩
  unfold interval at *
  grind

end Talmud.ImmediateExamination
