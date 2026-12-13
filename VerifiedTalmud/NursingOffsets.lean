import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sotah 4:3:3. Meir and Judah disagree on duration. Rabban Simeon ben Gamliel adjusts both.
MODEL: elapsed whole months. Test the consequences of a common offset.
-/
namespace Talmud.NursingOffsets
open Catalog

def term (v : Person) (n : Nat) :=
  (v = «rabbi-meir» ∧ n=24) ∨ (v = «rabbi-yehudah-b-ilai» ∧ n=18)

def permits (v : Person) (termMonths elapsed : Nat) :=
  v = «rabban-shimon-b-gamliel-(ii)» ∧ termMonths ≤ elapsed + 3

theorem gap (m j elapsed : Nat) (a : term «rabbi-meir» m)
    (b : term «rabbi-yehudah-b-ilai» j) :
    (permits «rabban-shimon-b-gamliel-(ii)» j elapsed ∧
      ¬ permits «rabban-shimon-b-gamliel-(ii)» m elapsed) ↔
      15 ≤ elapsed ∧ elapsed < 21 := by
  simp [term,permits,«rabbi-meir»,«rabbi-yehudah-b-ilai»] at *
  omega

theorem inferredOffset (m j d : Nat) (a : term «rabbi-meir» m)
    (b : term «rabbi-yehudah-b-ilai» j) :
    (m-d=21 ∧ j-d=15) ↔ d=3 := by
  simp [term,«rabbi-meir»,«rabbi-yehudah-b-ilai»] at *
  omega

/-- The reported instruction keeps the full waiting period even after the child's death. -/
def arbela (v : Person) (elapsed : Nat) (_childAlive : Prop) :=
  v = «rebbi-mar-uqba» ∧ 24 ≤ elapsed

theorem postBereavement (n elapsed : Nat)
    (a : term «rabbi-meir» n) :
    (permits «rabban-shimon-b-gamliel-(ii)» n elapsed ∧
      ¬ arbela «rebbi-mar-uqba» elapsed False) ↔ 21 ≤ elapsed ∧ elapsed < 24 := by
  simp [term,arbela,permits,«rabbi-meir»,«rabbi-yehudah-b-ilai»] at *
  omega

end Talmud.NursingOffsets
