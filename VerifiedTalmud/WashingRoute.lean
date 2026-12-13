import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Berakhot  8:2:5. The four mil instruction for washing and hallah and
Abbahu's qualification in the name of Yose ben Hanina.
MODEL: one road in increasing whole mil. No demand to retrace.
-/
namespace Talmud.WashingRoute
open Catalog

def within (teacher : Person) (a b : Nat) :=
  teacher = «rabbi-shimon-b-lakish» ∧ b ≤ a + 4

def onRoute (speaker : Person) (a b : Nat) :=
  speaker = «rabbi-abahu» ∧ a ≤ b ∧ within «rabbi-shimon-b-lakish» a b

theorem jointStop (a b : Nat) :
    (∃ t, onRoute «rabbi-abahu» a t ∧ onRoute «rabbi-abahu» b t) ↔
      max a b ≤ min a b + 4 := by
  simp [onRoute,within]
  constructor
  · rintro ⟨_,_,_⟩
    omega
  · exact fun h => ⟨max a b, by omega⟩

theorem routeInterval (a b t : Nat) (h : a ≤ b) :
    (∀ x, a ≤ x → x ≤ b → onRoute «rabbi-abahu» x t) ↔ b ≤ t ∧ t ≤ a + 4 := by
  simp [onRoute,within]
  constructor
  · intro p
    exact ⟨(p b h (Nat.le_refl _)).1,(p a (Nat.le_refl _) h).2⟩
  · intro _ _ _ _
    omega

theorem distanceAlone :
    ¬∃ test : Nat → Prop, ∀ a b, test (max a b - min a b) ↔ onRoute «rabbi-abahu» a b := by
  rintro ⟨_, h⟩
  have front := h 0 4
  have back := h 4 0
  simp [onRoute,within] at front back
  exact back front

theorem stopSpacing (a b gap : Nat) (ordered : a ≤ b) :
    (∃ t, a ≤ t ∧ within «rabbi-shimon-b-lakish» a (t + gap) ∧
      onRoute «rabbi-abahu» b t ∧ onRoute «rabbi-abahu» b (t + gap)) ↔ b - a + gap ≤ 4 := by
  simp [onRoute, within]
  constructor
  · rintro ⟨_,_,_⟩
    omega
  · exact fun h => ⟨b,by omega⟩

end Talmud.WashingRoute
