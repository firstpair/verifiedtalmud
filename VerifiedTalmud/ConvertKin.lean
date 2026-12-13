import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 11:2:5. Meir and Judah on existing unions.
MODEL: Compare a half sister with the mother's half sister. Maternal means maternal in the relevant sibling pair. Test only positive separation requirements stated in this clause. The father's sister is compared only for Meir, who explicitly permits retention.
-/
namespace Talmud.ConvertKin
open Catalog

inductive Link where
  | sister | maternalAunt | paternalAunt
  deriving DecidableEq

def separate (v : Person) (k : Link) (maternal : Prop) :=
  (v = «rabbi-meir» ∧ k ≠ .paternalAunt) ∨ (v = «rabbi-yehudah-b-ilai» ∧ maternal ∧ k ≠ .paternalAunt)

theorem bothDisputes (s a : Prop) :
    (separate «rabbi-meir» .sister s ∧ ¬ separate «rabbi-yehudah-b-ilai» .sister s ∧
     separate «rabbi-meir» .maternalAunt a ∧ ¬ separate «rabbi-yehudah-b-ilai» .maternalAunt a)
      ↔ ¬ s ∧ ¬ a := by
  simp [separate, «rabbi-meir», «rabbi-yehudah-b-ilai»]

theorem asymmetric (s a : Prop) :
    ((separate «rabbi-yehudah-b-ilai» .sister s ↔ separate «rabbi-yehudah-b-ilai» .maternalAunt a) ∧
      (separate «rabbi-meir» .sister s ↔ separate «rabbi-meir» .maternalAunt a)) ↔
      (s ↔ a) := by
  simp [separate, «rabbi-meir», «rabbi-yehudah-b-ilai»]

theorem auntLimit (k : Prop) : separate «rabbi-meir» .maternalAunt k ∧
    ¬ separate «rabbi-meir» .paternalAunt k := by
  simp [separate]

end Talmud.ConvertKin
