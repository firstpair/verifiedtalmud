import VerifiedTalmud.Catalog
/-! 36b:17. TRANSMISSION Simlai remains a reporter while Yehoshua ben Levi changes roles. Do not resolve the generation of Yehuda Nesia from the title alone. -/
namespace Talmud.DoubleTradition
open Catalog

inductive Role where | reporter | source deriving DecidableEq
def role (p : Person) (alternate : Bool) :=
  if p = «rabbi-yehoshua-b-levi» ∧ alternate = false then Role.source else .reporter

theorem common (b : Bool) : role «rabbi-simlai» b = role «rabbi-yehoshua-b-levi» b ↔ b = true := by cases b <;> decide

theorem identify (a b : Bool) :
    role «rabbi-simlai» a = role «rabbi-simlai» b ∧ (role «rabbi-yehoshua-b-levi» a = role «rabbi-yehoshua-b-levi» b ↔ a = b) := by
  cases a <;> cases b <;> decide

end Talmud.DoubleTradition
