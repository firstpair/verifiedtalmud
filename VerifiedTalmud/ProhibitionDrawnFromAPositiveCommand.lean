import VerifiedTalmud.Catalog
/-! 34a:12. Only the listed animal may be eaten, not an impure animal. The flags mark a rule drawn from a positive command and an explicit negative command. A prohibition derived from a positive command has the status of a positive command; only an explicit negative is a prohibition. -/
namespace Talmud.ProhibitionDrawnFromAPositiveCommand
open Catalog

def words : List String := ["מותיב", "רבי", "ירמיה", "(ויקרא", "יא,", "ג)", "אותה", "תאכלו", "ולא", "בהמה", "טמאה", "ולאו", "הבא", "מכלל", "עשה", "עשה"]

abbrev status (fromPositive explicitNegative : Bool) : String := if explicitNegative then "prohibition" else if fromPositive then "positive" else "none"

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 0).take 3 = ["מותיב", "רבי", "ירמיה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 6).take 5 = ["אותה", "תאכלו", "ולא", "בהמה", "טמאה"]) ∧
    (status true false = "positive") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 11).take 5 = ["ולאו", "הבא", "מכלל", "עשה", "עשה"]) ∧
    (status true true = "prohibition" ∧ status false false = "none") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ProhibitionDrawnFromAPositiveCommand
