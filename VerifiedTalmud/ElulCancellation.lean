import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ElulCancellation
open Catalog

/- SOURCE: Shabbat 148b:8–10.
MODELING: Follow the response to Idi’s objection without assigning a generation. The case is an ordinary weekday retrospectively if Elul was full. Collectibility here is before remission on the restrictive hypothesis. -/

def cases (fullMonth : Prop) (collectible : Prop) (cancelled : Prop) := (cancelled ↔ fullMonth) ∧ (collectible ↔ fullMonth)

def attribution8 : List String := ["מתיב", "רב", "אידי", "בר", "אבין", "השוחט", "את", "הפרה", "וחילקה", "בראש", "השנה", "אם", "היה", "חדש", "מעובר", "משמט", "ואם", "לאו", "אינו", "משמט"]

def participant (p : Person) : Bool :=
  if p = «rav-idi-bar-avin-unspecified» then decide ((attribution8.drop 1).take 4 = ["רב", "אידי", "בר", "אבין"]) else
  false

theorem noCourtRecovery (fullMonth : Prop) (collectible : Prop) (cancelled : Prop) : (participant «rav-idi-bar-avin-unspecified» = true) ∧
    (cases fullMonth collectible cancelled → ¬(collectible ∧ ¬cancelled)) := by
  refine ⟨by decide, ?_⟩
  unfold cases at *
  grind

theorem nonremission  : (participant «rav-idi-bar-avin-unspecified» = true) ∧
    (cases False False False ∧ ¬cases False True False) := by
  refine ⟨by decide, ?_⟩
  unfold cases at *
  grind

end Talmud.ElulCancellation
