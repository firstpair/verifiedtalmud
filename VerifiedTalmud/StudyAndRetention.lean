import VerifiedTalmud.Catalog

namespace Talmud.StudyAndRetention
open Catalog

/- SOURCE: Shabbat 83b:10.
MODELING: Read Resh Lakish's image as devoted effort required for retention, and Jonathan's maxim as a norm of continued study. No guarantee of retention follows. -/

def retention (p : Person) (persists : Prop) (devotion : Prop) := p=«rabbi-shimon-b-lakish» ∧ (persists → devotion)

def attendance (p : Person) (continues : Prop) := p=«rabbi-yonatan» ∧ continues

theorem distinctClaims (persists : Prop) (devotion : Prop) (continues : Prop) : attendance «rabbi-yonatan» continues → retention «rabbi-shimon-b-lakish» persists devotion → ¬devotion → continues ∧ ¬persists := by
  unfold retention attendance at *
  grind

theorem noPromise (devotion : Prop) (continues : Prop) : attendance «rabbi-yonatan» continues → devotion → retention «rabbi-shimon-b-lakish» True devotion ∧ retention «rabbi-shimon-b-lakish» False devotion := by
  unfold retention attendance at *
  grind

end Talmud.StudyAndRetention
