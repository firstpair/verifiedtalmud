import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 11:5:2. The passage infers the narrower width report from Hiyya’s transmission about low ships. Section 3 presents a proposed pairing with the height rule.
MODEL: Compare two independent sufficient routes, confined to gaps at most four handbreadths and with tying, eruv and airspace conditions satisfied.
-/
namespace Talmud.TiedShips
open Catalog

def route (v : Person) (_width height : Nat) :=
  v=«rabbi-ammi» ∧ height≥10

theorem disagreement (w h : Nat) (lim : w≤4) :
    ¬(w<4 ↔ route «rabbi-ammi» w h) ↔
    (w=4 ∧ 10≤h) ∨ (w<4 ∧ h<10) := by
  simp [route] <;> omega

theorem noGround (w h : Nat) (lim : w≤4) :
    ¬(w<4 ∨ route «rabbi-ammi» w h) ↔ w=4 ∧ h<10 := by
  simp [route] <;> omega

theorem witnesses :
    (3<4 ∧ ¬ route «rabbi-ammi» 3 9) ∧
    (route «rabbi-ammi» 4 10 ∧ ¬(4<4)) := by
  simp [route]

end Talmud.TiedShips
