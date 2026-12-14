import VerifiedTalmud.Catalog
/-! 9a:9. The flags record an explicit verse, an a fortiori inference, and Rava’s view. Rava does not punish on the strength of an a fortiori inference. Abaye says it is no a fortiori at all: is good worse than bad? So flogging follows for him. -/
namespace Talmud.NoPunishmentFromAFortiori
open Catalog

def words : List String := ["ורבא", "אין", "עונשין", "מן", "הדין", "ואביי", "אמר", "לך", "הא", "לאו", "דינא", "הוא", "מי", "גרע", "טוב", "מרע"]

abbrev flogged (explicitVerse aFortiori ravaView : Bool) := explicitVerse || (!ravaView && aFortiori)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 3 = ["ורבא", "אין", "עונשין"]) else
  if p = «abaye» then decide ((words.drop 5).take 3 = ["ואביי", "אמר", "לך"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 1).take 4 = ["אין", "עונשין", "מן", "הדין"]) ∧
    (flogged false a true = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 12).take 4 = ["מי", "גרע", "טוב", "מרע"]) ∧
    (flogged false true false = true ∧ flogged true false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NoPunishmentFromAFortiori
