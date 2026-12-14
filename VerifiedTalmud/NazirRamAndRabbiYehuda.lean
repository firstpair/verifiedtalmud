import VerifiedTalmud.Catalog
/-! 98b:7. Abaye says it is needed for Rabbi Yehuda, for whom a kind mixed with its own kind is not nullified. The flags are: same kind, Rabbi Yehuda’s view, and the nazirite’s ram. That here, with the nazirite’s ram, it is nullified even for Rabbi Yehuda. -/
namespace Talmud.NazirRamAndRabbiYehuda
open Catalog

def words : List String := ["אמר", "אביי", "לא", "נצרכא", "אלא", "לרבי", "יהודה", "דאמר", "מין", "במינו", "לא", "בטיל", "קמ\"ל", "דהכא", "בטיל"]

abbrev nullified (sameKind yehudaView nazirRam : Bool) := !sameKind || !yehudaView || nazirRam

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 2 = ["אמר", "אביי"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 5).take 2 = ["לרבי", "יהודה"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 12 = ["אמר", "אביי", "לא", "נצרכא", "אלא", "לרבי", "יהודה", "דאמר", "מין", "במינו", "לא", "בטיל"]) ∧
    (nullified true true false = false ∧ nullified true false n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (s y : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 12).take 3 = ["קמ\"ל", "דהכא", "בטיל"]) ∧
    (nullified s y true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases y <;> decide

end Talmud.NazirRamAndRabbiYehuda
