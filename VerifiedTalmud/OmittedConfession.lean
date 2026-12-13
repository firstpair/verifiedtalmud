import VerifiedTalmud.Catalog
/-! 1:7:3. DISPUTE Compare the two express rulings when confession was omitted. Preserve the subsequent questions separately. -/
namespace Talmud.OmittedConfession
open Catalog

inductive CaseKind where | bull | goat | bloodLost | secondLot deriving DecidableEq
def replaceAnimal (p : Person) : CaseKind → Option Bool
  | .bull | .goat => some (decide (p = «rabbi-yehudah-b-ilai»))
  | .bloodLost | .secondLot => none

theorem settled (k : CaseKind) :
    replaceAnimal «rabbi-yehudah-b-ilai» k ≠ replaceAnimal «shimon-bar-yochai» k ↔ k = .bull ∨ k = .goat := by
  cases k <;> decide

theorem same (p : Person) : replaceAnimal p .bull = replaceAnimal p .goat := by rfl

theorem direction (k : CaseKind) :
    replaceAnimal «rabbi-yehudah-b-ilai» k = some true ↔ replaceAnimal «shimon-bar-yochai» k = some false := by
  cases k <;> decide

end Talmud.OmittedConfession
