import VerifiedTalmud.Catalog

namespace Talmud.SilkWaiver
open Catalog

/- SOURCE: Ketubot 39b:2.
MODELING: Analyze the property analogy reported by Nahman before its rejection. Restrict to waiver by the owner and draw no conclusion about personal rights. -/

def analogy (p : Person) (owns : Prop) (permission : Prop) (waives : Prop) := p=«rav-nachman-b-yaakov» ∧ (owns ∧ permission → waives)

def authority (owns : Prop) (waives : Prop) := waives → owns

theorem missingPremise (owns : Prop) (permission : Prop) (waives : Prop) : permission → ¬owns → authority owns waives → analogy «rav-nachman-b-yaakov» owns permission waives ∧ ¬waives := by
  unfold analogy authority at *
  grind

theorem roleOfTitle (owns : Prop) (permission : Prop) (waives : Prop) : permission → analogy «rav-nachman-b-yaakov» owns permission waives → authority owns waives → (waives ↔ owns) := by
  unfold analogy authority at *
  grind

end Talmud.SilkWaiver
