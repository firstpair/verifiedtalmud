import VerifiedTalmud.Catalog

/-!
SOURCE: Sukkah 14a:11-13. Pappa clarifies Shmuel's reading against Rav’s account in :11.
MODEL: Classify the width where the tannaitic disagreement applies, separately from the common ruling.
-/
namespace Talmud.BoardDisputeBands
open Catalog

def disputed (v : Person) (width unit : Nat) :=
  if v=«rav» then 4*unit≤width else 3*unit≤width ∧ width<4*unit

theorem partitionBands (w u : Nat) :
    disputed «rav» w u ∨ disputed «rav-pappa» w u ↔ 3*u≤w := by
  simp [disputed,«rav»,«rav-pappa»]; omega

theorem disjoint (w u : Nat) :
    ¬(disputed «rav» w u ∧ disputed «shmuel-(amora)» w u) := by
  simp [disputed,«rav»,«shmuel-(amora)»] <;> omega

theorem transition (w u : Nat) (_p : 0<u) :
    disputed «rav-pappa» w u ∧ disputed «rav» (w+1) u ↔ w+1=4*u := by
  simp [disputed,«rav»,«rav-pappa»]; omega

end Talmud.BoardDisputeBands
