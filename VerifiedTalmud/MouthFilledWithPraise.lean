import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 51a:1. The first flag marks food in the mouth, the second food that becomes disgusting if removed. The answer is no: it must be removed. The mouth must be filled with praise, so only an empty mouth may bless, whatever the food. -/
namespace Talmud.MouthFilledWithPraise
open Catalog

def words : List String := ["במידי", "דלא", "ממאיס", "נמי", "לסלקינהו", "לצד", "אחד", "וליברך", "תרגמא", "רב", "יצחק", "קסקסאה", "קמיה", "דרבי", "יוסי", "בר", "אבין", "משמיה", "דרבי", "יוחנן", "משום", "שנאמר", "(תהלים", "עא,", "ח)", "ימלא", "פי", "תהלתך"]

abbrev mayBless (foodInMouth _becomesDisgusting : Bool) := !foodInMouth

def inPassage (p : Person) : Bool :=
  if p = «rav-yitzhak-kaskesaa» then decide ((words.drop 9).take 3 = ["רב", "יצחק", "קסקסאה"]) else
  if p = «rebbi-yose-b-rebbu-abun» then decide ((words.drop 14).take 3 = ["יוסי", "בר", "אבין"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 17).take 3 = ["משמיה", "דרבי", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rav-yitzhak-kaskesaa» = true ∧
     inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 8 = ["במידי", "דלא", "ממאיס", "נמי", "לסלקינהו", "לצד", "אחד", "וליברך"]) ∧
    (mayBless true false = false ∧ mayBless true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Bool) :
    (inPassage «rav-yitzhak-kaskesaa» = true ∧
     inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 25).take 3 = ["ימלא", "פי", "תהלתך"]) ∧
    (mayBless false d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.MouthFilledWithPraise
