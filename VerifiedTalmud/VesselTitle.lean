import VerifiedTalmud.Catalog

namespace Talmud.VesselTitle
open Catalog

/- SOURCE: Jerusalem Talmud Bava Batra 5:4:1–2.
MODELING: For the wine or oil example use the two reports explaining the measuring vessel as belonging to a third party. Track only the party receiving a price change. Do not apply the broker breakage rule. -/

inductive Owner where | buyer | seller | third
open Owner
def forBuyer (p : Person) (v : Owner) (full : Prop) :=
  (p = «shmuel-(amora)» ∨ p = «rabbi-ila-jerusalem») ∧ (v = buyer ∨ v = third ∧ full)

theorem distinguishes (v : Owner) :
    (forBuyer «shmuel-(amora)» v True ∧ ¬ forBuyer «shmuel-(amora)» v False) ↔
      v = third := by
  cases v <;> simp [forBuyer]

theorem observations (v : Owner) :
    (∀ f : Prop, forBuyer «rabbi-ila-jerusalem» v f ↔ f) ↔ v = third := by
  constructor
  · intro h
    have a := (h True).mpr trivial
    have b := (h False).mp
    cases v <;> simp [forBuyer] at *
  · rintro rfl f
    simp [forBuyer]

end Talmud.VesselTitle
