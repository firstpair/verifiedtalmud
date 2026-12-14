import VerifiedTalmud.Catalog
/-! 20a:9–10. The flags mark the liquids of the first clause and of the last clause; the other two stages are the vessel and the food. With both, the chain has four stages although the baraita says three, so one must be cut. Only Rabbi Yehuda held that liquids defile a vessel, and he retracted, so the first-clause liquids are not removed; cutting the last-clause liquids leaves the three stages the baraita counts. -/
namespace Talmud.ThreeImpuritiesOrFour
open Catalog

def paragraph9 : List String := ["תני", "תנא", "קמיה", "דרב", "ששת", "שרץ", "מטמא", "את", "המשקין", "ומשקין", "מטמאין", "את", "הכלי", "וכלי", "מטמא", "את", "האוכלין", "והאוכלין", "מטמאין", "את", "המשקין", "ולמדנו", "שלש", "טומאות", "בשרץ", "הני", "ארבעה", "הן", "גוז", "משקין", "דרישא"]
def paragraph10 : List String := ["אדרבה", "גוז", "משקין", "דסיפא", "לא", "אשכחן", "תנא", "דאמר", "משקין", "מטמאין", "כלי", "אלא", "רבי", "יהודה", "והדר", "ביה", "וסימניך", "נזייתא"]

def words : List String := paragraph9 ++ paragraph10
abbrev stages (firstLiquids lastLiquids : Bool) : Nat := 2 + (if firstLiquids then 1 else 0) + (if lastLiquids then 1 else 0)

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 2).take 3 = ["קמיה", "דרב", "ששת"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 42).take 3 = ["אלא", "רבי", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 21).take 7 = ["ולמדנו", "שלש", "טומאות", "בשרץ", "הני", "ארבעה", "הן"]) ∧
    (stages true true = 4 ∧ stages false true = 3 ∧ stages true false = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 35).take 12 = ["לא", "אשכחן", "תנא", "דאמר", "משקין", "מטמאין", "כלי", "אלא", "רבי", "יהודה", "והדר", "ביה"]) ∧
    (stages true false = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeImpuritiesOrFour
