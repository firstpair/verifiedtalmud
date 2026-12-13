import VerifiedTalmud.Catalog
/-! 45a:11. The report joins the title with a conjunction. The question repeats it without that conjunction. The underlying three words match after removing the prefix. The question is immediately followed by the single title Rabbi. Its three preceding words restate the name being identified. This checks the textual link without adding another person. -/
namespace Talmud.AbayeAndTheIdentityInRavinsReport
open Catalog

def words : List String := ["אמר", "ליה", "אביי", "מאי", "חזית", "דסמכת", "אדרב", "דימי", "סמוך", "אדרבין", "דכי", "אתא", "רבין", "אמר", "רבי", "נתן", "ורבי", "יהודה", "הנשיא", "מורים", "בה", "להיתירא", "ומאן", "רבי", "יהודה", "הנשיא", "רבי"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 23).take 3).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 2).take 1 = ["אביי"]) else
  if p = «rav-dimi» then decide ((words.drop 6).take 2 = ["אדרב", "דימי"]) else
  if p = «ravin» then decide ((words.drop 12).take 1 = ["רבין"]) else
  if p = «rabbi-natan-habavli» then decide ((words.drop 15).take 1 = ["נתן"]) else
  if p = «rabi» then decide ((words.drop 17).take 2 = ["יהודה", "הנשיא"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     inPassage «rav-dimi» = true ∧
     inPassage «ravin» = true ∧
     inPassage «rabbi-natan-habavli» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 3).take 5 = ["מאי", "חזית", "דסמכת", "אדרב", "דימי"] ∧
     (words.drop 8).take 2 = ["סמוך", "אדרבין"] ∧
     (words.drop 16).take 6 = ["ורבי", "יהודה", "הנשיא", "מורים", "בה", "להיתירא"]) ∧
    (let a := (((words.drop 16).take 3).map letters); let b := (((words.drop 23).take 3).map letters); hits.length = 1 ∧ (a.headD []).tail = b.headD [] ∧ a.tail = b.tail) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     inPassage «rav-dimi» = true ∧
     inPassage «ravin» = true ∧
     inPassage «rabbi-natan-habavli» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 22).take 5 = ["ומאן", "רבי", "יהודה", "הנשיא", "רבי"] ∧
     (words.drop 14).take 5 = ["רבי", "נתן", "ורבי", "יהודה", "הנשיא"]) ∧
    (hits.getLast?.getD 0 + 4 = words.length ∧ words.getLast? = ((words.drop 14).take 2).head?) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AbayeAndTheIdentityInRavinsReport
