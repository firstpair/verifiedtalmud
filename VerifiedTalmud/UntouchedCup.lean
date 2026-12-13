import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sotah 1:7:3. Meir’s parable distinguishes pouring the drink away from leaving it untouched. The latter is identified with Pappos.
MODEL: Restrict to four described responses. Compare the information in observing drinking, pouring out and tasting the fly.
-/
namespace Talmud.UntouchedCup
open Catalog

inductive Response where
  | ordinary | pour | leave | taste
  deriving DecidableEq

open Response

def identifies (author subject : Person) (r : Response) :=
  author=«rabbi-meir» ∧ subject=«pappos-b-yehudah» ∧ r=leave

def drinks (r : Response) := r=ordinary ∨ r=taste

theorem distinguish (r : Response) :
    identifies «rabbi-meir» «pappos-b-yehudah» r ↔ ¬drinks r ∧ r≠pour := by
  cases r <;> simp [identifies, drinks]

theorem insufficient (f : Prop → Prop) :
    ¬∀ r, identifies «rabbi-meir» «pappos-b-yehudah» r ↔ f (drinks r) := by
  intro h
  have a := h pour
  have b := h leave
  simp [identifies, drinks] at a b
  exact a b

end Talmud.UntouchedCup
