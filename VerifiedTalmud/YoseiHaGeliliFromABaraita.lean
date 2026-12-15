import VerifiedTalmud.Catalog
/-! 8b:13. After its first derivation is rejected, the Gemara says his reason comes “from here”, a baraita. The first flag marks the earlier derivation rejected, the second a baraita source. The baraita is Rabbi Yirmeya’s teaching (left unnamed: the catalog has no Tanna of that name). Without a baraita the reason is not given. -/
namespace Talmud.YoseiHaGeliliFromABaraita
open Catalog

def words : List String := ["אלא", "טעמא", "דר'", "יוסי", "הגלילי", "מהכא", "דתניא", "היה", "רבי", "ירמיה", "אומר", "נאמר"]

abbrev sourceIs (firstRejected fromBaraita : Bool) : Bool := firstRejected && fromBaraita

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-hagelili» then decide ((words.drop 3).take 2 = ["יוסי", "הגלילי"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 3).take 3 = ["יוסי", "הגלילי", "מהכא"]) ∧
    (sourceIs true true = true ∧ sourceIs false b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 6).take 6 = ["דתניא", "היה", "רבי", "ירמיה", "אומר", "נאמר"]) ∧
    (sourceIs r false = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.YoseiHaGeliliFromABaraita
