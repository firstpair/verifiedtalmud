import VerifiedTalmud.Catalog
/-! 50a:11. DISPUTE In Abaye’s objection distinguish the two classes of lost communal offerings for which replacements were designated. -/
namespace Talmud.CommunalLossReplacement
open Catalog

inductive Group where | atonement | idolatry deriving DecidableEq
inductive Path where | death | grazeAndSell deriving DecidableEq
def fate (p : Person) (_ : Group) : Path := if p = «rabbi-yehudah-b-ilai» then .death else .grazeAndSell

theorem across (a b : Group) : fate «rabbi-yehudah-b-ilai» a ≠ fate «shimon-bar-yochai» b := by cases a <;> cases b <;> decide

theorem uniform (a b : Group) :
    fate «rabbi-yehudah-b-ilai» a = fate «rabbi-yehudah-b-ilai» b ∧ fate «shimon-bar-yochai» a = fate «shimon-bar-yochai» b := by cases a <;> cases b <;> decide

end Talmud.CommunalLossReplacement
