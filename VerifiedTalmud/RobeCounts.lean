import VerifiedTalmud.Catalog
/-! Zevachim 88b:3–4. SOURCE: two totals for bells and an analogous
numerical dispute over appearances. MODEL: equal sides. Keep the two named
positions on appearances separate from the speakers on the robe. -/
namespace Talmud.RobeCounts
open Catalog

def shades (p : Person) (n : Nat) :=
  (p = «rabbi-dosa-b-harkinas» ∧ n = 36) ∨ (p = «akavyah-b-mahalalel» ∧ n = 72)
def aligned (p : Person) (side : Nat) := shades p (side + side)

theorem uniqueSide (a b n : Nat) (ha : a + a = n) (hb : b + b = n) : a = b := by omega

theorem small (k : Nat) : aligned «rabbi-dosa-b-harkinas» k ↔ k = 18 := by
  have h : «rabbi-dosa-b-harkinas» ≠ «akavyah-b-mahalalel» := by decide
  simp [aligned, shades, h]
  omega

theorem large (k : Nat) : aligned «akavyah-b-mahalalel» k ↔ k = 36 := by
  have h : «akavyah-b-mahalalel» ≠ «rabbi-dosa-b-harkinas» := by decide
  simp [aligned, shades, h]
  omega

theorem twice (a b : Nat) (ha : aligned «rabbi-dosa-b-harkinas» a) (hb : aligned «akavyah-b-mahalalel» b) :
    b = 2*a ∧ a ≠ b := by
  rw [small] at ha
  rw [large] at hb
  omega

theorem doubleRole : shades «rabbi-dosa-b-harkinas» 36 ∧ aligned «akavyah-b-mahalalel» 36 ∧ ¬aligned «rabbi-dosa-b-harkinas» 36 := by
  rw [large,small]
  exact ⟨.inl ⟨rfl,rfl⟩,rfl,by decide⟩

end Talmud.RobeCounts
