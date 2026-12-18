import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.HandOfThePoor
open Catalog

/- SOURCE: Bava Kamma 36b:16–17.
MODELING: Treat Yosef’s court as able to receive in the beneficiaries’ stead in the reported pledge. Compare an alternative requiring physical presence. -/

def agency (p : Person) (pledged : Prop) (present : Prop) (court : Prop) (vested : Prop) := p=«rav-yosef-b-chiyya» ∧ (vested ↔ pledged ∧ (present ∨ court))

def physical (pledged : Prop) (present : Prop) (vested : Prop) := vested ↔ pledged ∧ present

def attribution17 : List String := ["א\"ל", "רב", "יוסף", "כבר", "זכו", "ביה", "עניים", "ואף", "על", "גב", "דליכא", "עניים", "הכא", "אנן", "יד", "עניים", "אנן", "דאמר", "רב", "יהודה", "אמר", "שמואל", "יתומים"]

def participant (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((attribution17.drop 18).take 2 = ["רב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((attribution17.drop 21).take 1 = ["שמואל"]) else
  false

theorem distinguishingCase (pledged : Prop) (present : Prop) (court : Prop) (vested : Prop) : (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «shmuel-(amora)» = true) ∧
    (agency «rav-yosef-b-chiyya» pledged present court vested → (¬physical pledged present vested ↔ pledged ∧ court ∧ ¬present)) := by
  refine ⟨by decide, ?_⟩
  unfold agency physical at *
  grind

theorem inferenceFromVesting (pledged : Prop) (present : Prop) (court : Prop) (vested : Prop) : (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «shmuel-(amora)» = true) ∧
    (agency «rav-yosef-b-chiyya» pledged present court vested → vested → ¬present → pledged ∧ court) := by
  refine ⟨by decide, ?_⟩
  unfold agency at *
  grind

end Talmud.HandOfThePoor
