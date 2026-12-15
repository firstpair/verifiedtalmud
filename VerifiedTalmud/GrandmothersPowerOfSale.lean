import VerifiedTalmud.Catalog
/-! 125b:5–6. For Rabbah’s argument assume a valid prior sale removes the property from the later gift. Contrast Elazar’s present-grant language without deriving further sale rules from it. Only vary exercise of the power of sale recognized in the western explanation. -/
namespace Talmud.GrandmothersPowerOfSale
open Catalog

def paragraph5 : List String := ["א\"ר", "אלעזר", "דבר", "זה", "נפתח", "בגדולים", "ונסתיים", "בקטנים", "כל", "האומר", "אחריך", "כאומר", "מעכשיו", "דמי"]
def paragraph6 : List String := ["אמר", "רבה", "מסתברא", "טעמא", "דבני", "מערבא", "דאי", "קדים", "סבתא", "וזבנא", "זבינה", "זביני"]

def words : List String := paragraph5 ++ paragraph6
abbrev secureAgainstSale (maySell sold : Bool) := !(maySell && sold)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 0).take 2 = ["א\"ר", "אלעזר"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 15).take 1 = ["רבה"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 0).take 2 = ["א\"ר", "אלעזר"] ∧
     (words.drop 8).take 6 = ["כל", "האומר", "אחריך", "כאומר", "מעכשיו", "דמי"] ∧
     (words.drop 14).take 6 = ["אמר", "רבה", "מסתברא", "טעמא", "דבני", "מערבא"] ∧
     (words.drop 20).take 6 = ["דאי", "קדים", "סבתא", "וזבנא", "זבינה", "זביני"]) ∧
    (secureAgainstSale true s = false ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 20).take 6 = ["דאי", "קדים", "סבתא", "וזבנא", "זבינה", "זביני"]) ∧
    (¬ ∀ s : Bool, secureAgainstSale true s = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GrandmothersPowerOfSale
