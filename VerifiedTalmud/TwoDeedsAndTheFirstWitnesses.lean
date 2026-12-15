import VerifiedTalmud.Catalog
/-! 44a:6–7. Fix two sales or two gifts. Both accounts accept displacement of the first deed. Leave the numbered identity of Rafram open. The second coordinate marks suspicion from admitted invalidity. Rav Aha’s waiver of the earlier lien need not impugn the witnesses. -/
namespace Talmud.TwoDeedsAndTheFirstWitnesses
open Catalog

def paragraph6 : List String := ["אלא", "אי", "שניהם", "במכר", "שניהם", "במתנה", "ביטל", "שני", "את", "הראשון", "מאי", "טעמא", "רפרם", "אמר", "אימר", "אודויי", "אודי", "ליה", "רב", "אחא", "אמר", "אימר", "אחולי", "אחליה", "לשיעבודיה"]
def paragraph7 : List String := ["מאי", "בינייהו", "איכא", "בינייהו", "אורועי", "סהדי"]

def words : List String := paragraph6 ++ paragraph7
inductive Account where | admission | waiver deriving DecidableEq
abbrev deedEffects (a : Account) := (true, decide (a = .admission))

def inPassage (p : Person) : Bool :=
  if p = «rav-aha» then decide ((words.drop 18).take 2 = ["רב", "אחא"]) else
  false

theorem textualCase  :
    (inPassage «rav-aha» = true ∧
     (words.drop 6).take 4 = ["ביטל", "שני", "את", "הראשון"] ∧
     (words.drop 12).take 13 = ["רפרם", "אמר", "אימר", "אודויי", "אודי", "ליה", "רב", "אחא", "אמר", "אימר", "אחולי", "אחליה", "לשיעבודיה"]) ∧
    ((deedEffects .admission).1 = true ∧ (deedEffects .waiver).1 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Account) :
    (inPassage «rav-aha» = true ∧
     (words.drop 25).take 6 = ["מאי", "בינייהו", "איכא", "בינייהו", "אורועי", "סהדי"]) ∧
    ((deedEffects a).2 = true ↔ a = .admission) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TwoDeedsAndTheFirstWitnesses
