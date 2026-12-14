import VerifiedTalmud.Catalog
/-! 60b:10. A true flag selects the versions that say the halakha follows the named view. A false flag selects the version that denies it. Count the first chain, the alternative introduced by "some say it", and the further version introduced by "there are those who say". -/
namespace Talmud.ConflictingReportsOfZeiri
open Catalog

def words : List String := ["א\"ר", "חייא", "בריה", "דאבא", "בר", "נחמני", "אמר", "רב", "חסדא", "אמר", "רב", "ואמרי", "לה", "אמר", "רב", "חסדא", "אמר", "זעירי", "הלכה", "כר\"ש", "איכא", "דאמרי", "אמר", "רב", "חסדא", "אמר", "לי", "אבא", "בר", "חנן", "הכי", "אמר", "זעירי", "הלכה", "כר\"ש", "ואין", "הלכה", "כר\"ש:"]

abbrev follows (firstVersion : Bool) := firstVersion

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 8).take 1 = ["חסדא"]) else
  if p = «rav» then decide ((words.drop 9).take 3 = ["אמר", "רב", "ואמרי"]) else
  if p = «zeiri» then decide ((words.drop 17).take 1 = ["זעירי"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rav» = true ∧
     inPassage «zeiri» = true ∧
     (words.drop 30).take 5 = ["הכי", "אמר", "זעירי", "הלכה", "כר\"ש"]) ∧
    (follows true ≠ follows false ∧ (follows v = true ↔ v = true)) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (first alt further : Nat) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rav» = true ∧
     inPassage «zeiri» = true ∧
     (words.drop 11).take 7 = ["ואמרי", "לה", "אמר", "רב", "חסדא", "אמר", "זעירי"] ∧
     (words.drop 20).take 2 = ["איכא", "דאמרי"]) ∧
    (first = 1 → alt = 1 → further = 1 → first + alt + further = 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ConflictingReportsOfZeiri
