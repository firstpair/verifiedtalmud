import VerifiedTalmud.Catalog
/-! 119b:3. Yose son of Yehuda’s account. Model which of the two visitors speaks and which answers, not the outcome the next Sabbath. -/
namespace Talmud.FridayVisitors
open Catalog

def first (p : Person) (lamp table bed : Bool) := p = «rabbi-yose-b-yehudah» ∧ lamp && table && bed
def answers (p : Person) (lamp table bed : Bool) := p = «rabbi-yose-b-yehudah» ∧ ¬first p lamp table bed
theorem roles (a b c : Bool) :
    (first «rabbi-yose-b-yehudah» a b c ∨ answers «rabbi-yose-b-yehudah» a b c) ∧ ¬(first «rabbi-yose-b-yehudah» a b c ∧ answers «rabbi-yose-b-yehudah» a b c) := by
  unfold answers; grind
theorem changes (b c : Bool) :
    (answers «rabbi-yose-b-yehudah» false b c ∧ first «rabbi-yose-b-yehudah» true b c) ↔ b ∧ c := by
  simp [answers,first]
theorem uncertain : ¬first «rabbi-yose-b-yehudah» true false false ∧ ¬first «rabbi-yose-b-yehudah» false true true ∧
    first «rabbi-yose-b-yehudah» true true true := by simp [first]

end Talmud.FridayVisitors
