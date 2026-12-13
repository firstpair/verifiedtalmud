import VerifiedTalmud.Catalog
/-! 47b:7-9. Rabbi Elazar cites Ruth 1:18. Represent the dialogue reconstructed from 1:16–17 in its reported order. The characters are identified by the biblical context. -/
namespace Talmud.RuthAndNaomiReplies
open Catalog

inductive Topic where | boundary | lodging | commands | worship | death | burial deriving DecidableEq
def exchange (teacher learner : Person) : List Topic :=
  if teacher = «naomi» ∧ learner = «ruth» then [.boundary, .lodging, .commands, .worship, .death, .burial] else []
def continued (teacher learner : Person) (resolved : Bool) :=
  decide (teacher = «naomi» ∧ learner = «ruth») && !resolved

theorem sequence  :
    (exchange «naomi» «ruth»).take 2 = [.boundary, .lodging] ∧ (exchange «naomi» «ruth»).length = 6 := by decide

theorem stopping (r : Bool) :
    continued «naomi» «ruth» r = false ↔ r = true := by cases r <;> decide

end Talmud.RuthAndNaomiReplies
