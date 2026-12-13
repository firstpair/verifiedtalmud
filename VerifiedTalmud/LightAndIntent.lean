import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 16:9:2. Samuel turned back after seeing his host work on personal papers. Compare the mixed-purpose objection.
MODEL: Separate evidence of the host's own purpose from independent exclusion of a guest purpose.
-/
namespace Talmud.LightAndIntent
open Catalog

def accounted (v : Person) (own guest : Prop) :=
  v=«shmuel-(amora)» ∧ own ∧ ¬guest

theorem necessary (o g : Prop) (h : o) :
    ¬accounted «shmuel-(amora)» o g ↔ g := by
  simp [accounted,h]

theorem countermodel :
    ∃ o g : Prop, o ∧ ¬accounted «shmuel-(amora)» o g ∧ accounted «shmuel-(amora)» o (¬g) := by
  exact ⟨True,True,by simp [accounted]⟩

end Talmud.LightAndIntent
