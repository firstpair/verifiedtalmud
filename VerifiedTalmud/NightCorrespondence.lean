import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Pesachim 9:3:4. Zeira states both the affirmative and negative links between Hallel and the pilgrimage offering.
MODEL: Test only nights under discussion, without applying the correspondence to other festivals.
-/
namespace Talmud.NightCorrespondence
open Catalog

def linked (v : Person) (h g : Prop) :=
  v=«rav-zera» ∧ (h → g) ∧ (¬h → ¬g)

theorem conversion (h g : Prop) :
    linked «rav-zera» h g ↔ (g ↔ h) := by
  simp [linked]; grind

theorem transfer (a b x y : Prop) (h : linked «rav-zera» a x) (k : linked «rav-zera» b y) :
    (a ↔ b) ↔ (x ↔ y) := by
  simp only [conversion] at *; grind

end Talmud.NightCorrespondence
