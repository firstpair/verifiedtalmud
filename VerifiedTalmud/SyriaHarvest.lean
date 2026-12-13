import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Maasrot 5:2:1,9–10. Syrian produce purchased separately or with land.
MODELING: compute the crop base subject to tithe, not the tithe itself.
Follow note 64 for Rabbi's proportional reading. Compare it with the
anonymous test only for a land purchase. Crop units are additive.
-/

namespace Talmud.SyriaHarvest
open Catalog

def included (teacher : Option Person) (early land : Prop) :=
  early ∧ (teacher = none ∨
    teacher = some «rabban-shimon-b-gamliel-(ii)» ∧ land)

theorem landException (early land : Prop) :
    (included none early land ∧
     ¬included (some «rabban-shimon-b-gamliel-(ii)») early land) ↔ early ∧ ¬land := by
  simp [included]
  grind

def base (judge : Option Person) (early : Prop) (old growth amount : Nat) :=
  (judge = some «rabi» ∧ amount = growth) ∨
  (judge = none ∧ ((early ∧ amount = old+growth) ∨ (¬early ∧ amount = 0)))

theorem exactMatch (early : Prop) (a g : Nat) :
    (∃ n, base none early a g n ∧ base (some «rabi») early a g n) ↔
    (early ∧ a = 0) ∨ (¬early ∧ g = 0) := by
  simp [base]

theorem proportionalInterior (a g x : Nat) (ha : 0 < a) (hg : 0 < g)
    (computed : base (some «rabi») True a g x) :
    (∀ early y, base none early a g y → (y < x ↔ ¬early) ∧ (x < y ↔ early)) := by
  simp [base] at *
  grind

theorem splitCrop (a b g h x y : Nat)
    (first : base (some «rabi») True a g x)
    (second : base (some «rabi») False b h y) :
    base (some «rabi») True (a+b) (g+h) (x+y) ∧
    (x+y = a+g ↔ a = h) := by
  simp [base] at *
  omega

end Talmud.SyriaHarvest
