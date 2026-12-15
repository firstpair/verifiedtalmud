import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 53b:9–10. The first flag marks a slave who lifted his master, the second Rabbi Shimon’s view. For the first tanna the master acquires him only when the slave lifts the master; Rabbi Shimon (ר"ש in a baraita, taken as Rabbi Shimon bar Yoḥai) says taking possession is no greater than lifting, which acquires everywhere, so the master acquires even by lifting the slave. Yirmeya Bira’a reports it from Rav Yehuda (bar Yeḥezkel); the ruling itself continues beyond this section. -/
namespace Talmud.LiftingASlaveForTheMaster
open Catalog

def paragraph9 : List String := ["מאי", "קאמר", "הכי", "קאמר", "הגביהו", "לרבו", "קנאו", "הגביה", "רבו", "לו", "לא", "קנאו", "אמר", "ר\"ש", "לא", "תהא", "חזקה", "גדולה", "מהגבהה", "שהגבהה", "קונה", "בכל", "מקום"]
def paragraph10 : List String := ["א\"ר", "ירמיה", "ביראה", "אמר", "רב", "יהודה", "האי", "מאן"]

def words : List String := paragraph9 ++ paragraph10
abbrev acquires (slaveLifts shimonView : Bool) : Bool := slaveLifts || shimonView
abbrev chain : List Person := [«yirmeya-biraa», «rav-yehudah-b-yechezkel»]

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 13).take 1 = ["ר\"ש"]) else
  if p = «yirmeya-biraa» then decide ((words.drop 24).take 2 = ["ירמיה", "ביראה"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 27).take 2 = ["רב", "יהודה"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «yirmeya-biraa» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 4).take 8 = ["הגביהו", "לרבו", "קנאו", "הגביה", "רבו", "לו", "לא", "קנאו"]) ∧
    (acquires true s = true ∧ acquires false false = false ∧ acquires false true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «yirmeya-biraa» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 23).take 6 = ["א\"ר", "ירמיה", "ביראה", "אמר", "רב", "יהודה"]) ∧
    (chain.length = 2 ∧ chain.head? = some «yirmeya-biraa» ∧ chain.getLast? = some «rav-yehudah-b-yechezkel») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LiftingASlaveForTheMaster
