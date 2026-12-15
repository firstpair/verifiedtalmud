import VerifiedTalmud.Catalog
/-! 89b:16. The flags mark that the item is already consecrated and that it is now consecrated again. One partner set aside a lamb for his Pesach and the other money for his Pesach; each consecration takes effect on non-sacred property only. Ulla and Rabbi Oshaya are named as alternative attributions. When the money is used to buy into the lamb, the lamb is already sacred; a second consecration cannot take effect on it, which is why the money in his hand is taught to be non-sacred. -/
namespace Talmud.LambAndMoneyForOnePesach
open Catalog

def words : List String := ["אמר", "עולא", "ואיתימא", "ר'", "אושעיא", "אפשר", "ידעי", "חברין", "בבלאי", "טעמא", "דהאי", "מלתא", "זה", "הפריש", "טלה", "לפסחו", "וזה", "הפריש", "מעות", "לפסחו", "היאך", "הקדש", "חל", "על", "הקדש", "דקתני", "מעות", "שבידו", "חולין"]

abbrev sanctityTakes (alreadySacred consecrated : Bool) : Bool := consecrated && !alreadySacred

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 1).take 1 = ["עולא"]) else
  if p = «rabbi-oshaya» then decide ((words.drop 3).take 2 = ["ר'", "אושעיא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 12).take 8 = ["זה", "הפריש", "טלה", "לפסחו", "וזה", "הפריש", "מעות", "לפסחו"]) ∧
    (sanctityTakes false true = true ∧ sanctityTakes a false = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (n : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 20).take 5 = ["היאך", "הקדש", "חל", "על", "הקדש"]) ∧
    (sanctityTakes true n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.LambAndMoneyForOnePesach
