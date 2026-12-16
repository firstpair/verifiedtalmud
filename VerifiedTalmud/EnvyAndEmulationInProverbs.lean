import VerifiedTalmud.Catalog
/-! 7b:17. The preceding discussion interprets the warning as a prohibition on emulating wrongdoers. The second field tracks the positive direction. Along with rejecting imitation, the verse directs the heart toward reverence throughout the day. -/
namespace Talmud.EnvyAndEmulationInProverbs
open Catalog

def words : List String := ["ואומר", "(משלי", "כג,", "יז)", "אל", "יקנא", "לבך", "בחטאים", "כי", "אם", "ביראת", "ה'", "כל", "היום"]

abbrev directions559 (emulate reverence : Bool) := (!emulate,reverence)

theorem textualCase (e r : Bool) :
    ((words.drop 4).take 4 = ["אל", "יקנא", "לבך", "בחטאים"]) ∧
    ((directions559 e r).1 = true ↔ e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases r <;> decide

theorem consequence (e r : Bool) :
    ((words.drop 8).take 6 = ["כי", "אם", "ביראת", "ה'", "כל", "היום"]) ∧
    (directions559 e r = (true,true) ↔ e = false ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases r <;> decide

end Talmud.EnvyAndEmulationInProverbs
