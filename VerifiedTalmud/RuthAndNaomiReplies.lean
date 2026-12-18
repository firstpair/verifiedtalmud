import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 47b:7-9. Rabbi Elazar cites Ruth 1:18. Represent the dialogue reconstructed from 1:16–17 in its reported order. The characters are identified by the biblical context. -/
namespace Talmud.RuthAndNaomiReplies
open Catalog

inductive Topic where | boundary | lodging | commands | worship | death | burial deriving DecidableEq
def exchange (teacher learner : Person) : List Topic :=
  if teacher = «naomi» ∧ learner = «ruth» then [.boundary, .lodging, .commands, .worship, .death, .burial] else []
def continued (teacher learner : Person) (resolved : Bool) :=
  decide (teacher = «naomi» ∧ learner = «ruth») && !resolved

def attribution7 : List String := ["(ומודיעים", "אותו", "עון", "שכחה", "ופאה):", "ואין", "מרבים", "עליו", "ואין", "מדקדקים", "עליו:", "אמר", "רבי", "אלעזר", "מאי", "קראה", "דכתיב", "(רות", "א,", "יח)", "ותרא", "כי", "מתאמצת", "היא", "ללכת", "אתה", "ותחדל", "לדבר", "אליה"]

def participant (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((attribution7.drop 12).take 2 = ["רבי", "אלעזר"]) else
  false

theorem sequence  :
    (participant «rabbi-elazar-b-pedat» = true) ∧
    ((exchange «naomi» «ruth»).take 2 = [.boundary, .lodging] ∧ (exchange «naomi» «ruth»).length = 6) := by
  refine ⟨by decide, ?_⟩
  decide

theorem stopping (r : Bool) :
    (participant «rabbi-elazar-b-pedat» = true) ∧
    (continued «naomi» «ruth» r = false ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.RuthAndNaomiReplies
