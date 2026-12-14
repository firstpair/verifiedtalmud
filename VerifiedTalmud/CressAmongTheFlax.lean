import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 107a:5–6. The first flag marks cress growing among the flax and the second cress already hardened with seed. Cress among the flax may be taken, since taking it weeds the field; cress on the boundary may not. Once the cress has hardened with seed, the loss to the flax is already done, so taking it is robbery wherever it grows. Ravin bar Rav Naḥman is written רבין בר ר״נ. -/
namespace Talmud.CressAmongTheFlax
open Catalog

def paragraph5 : List String := ["א\"ל", "רב", "יהודה", "לרבין", "בר", "ר\"נ", "רבין", "אחי", "הני", "תחלי", "דבי", "כיתנא", "אין", "בהן", "משום", "גזל", "עומדות", "על", "גבולין", "יש", "בהן", "משום", "גזל"]
def paragraph6 : List String := ["ואם", "הוקשו", "לזרע", "אפילו", "דבי", "כיתנא", "נמי", "יש", "בהם", "משום", "גזל", "מ\"ט", "מאי", "דאפסיד", "אפסיד"]

def words : List String := paragraph5 ++ paragraph6
abbrev robbery (amongFlax hardened : Bool) := !amongFlax || hardened

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 1).take 3 = ["רב", "יהודה", "לרבין"]) else
  if p = «ravin-b-rav-nahman» then decide ((words.drop 3).take 3 = ["לרבין", "בר", "ר\"נ"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «ravin-b-rav-nahman» = true ∧
     (words.drop 8).take 8 = ["הני", "תחלי", "דבי", "כיתנא", "אין", "בהן", "משום", "גזל"]) ∧
    (robbery true false = false ∧ robbery false h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (f h : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «ravin-b-rav-nahman» = true ∧
     (words.drop 23).take 11 = ["ואם", "הוקשו", "לזרע", "אפילו", "דבי", "כיתנא", "נמי", "יש", "בהם", "משום", "גזל"]) ∧
    (robbery f true = true ∧ (robbery f h = false ↔ f = true ∧ h = false)) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases h <;> decide

end Talmud.CressAmongTheFlax
