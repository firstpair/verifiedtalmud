import VerifiedTalmud.Catalog
/-! 117b:5–6. The flags mark a first witness whom the Torah credits and a contradicting witness who is alone. Ulla: where the Torah credits one witness he counts as two, and one does not stand against two. The flags mark a permission to marry granted before the denial and a denial by a single witness. Once permitted she keeps her permission and may marry even before marrying. -/
namespace Talmud.UllaOneWitnessAsTwo
open Catalog

def paragraph5 : List String := ["גמ׳", "טעמא", "דנשאת", "הא", "לא", "נשאת", "לא", "תנשא", "והאמר", "עולא", "כ\"מ", "שהאמינה", "תורה", "עד", "אחד", "הרי", "כאן", "שנים", "ואין", "דבריו", "של", "אחד", "במקום", "שנים"]
def paragraph6 : List String := ["הכי", "קאמר", "עד", "אחד", "אומר", "מת", "והתירוה", "להנשא", "ובא", "אחד", "ואמר", "לא", "מת", "לא", "תצא", "מהיתירה", "הראשון:"]

def words : List String := paragraph5 ++ paragraph6
abbrev overturns (firstCredited contradictorIsOne : Bool) := !(firstCredited && contradictorIsOne)
abbrev mayMarry (permittedBeforeDenial singleDenial : Bool) := permittedBeforeDenial || !singleDenial

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 9).take 1 = ["עולא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «ulla» = true ∧
     (words.drop 18).take 6 = ["ואין", "דבריו", "של", "אחד", "במקום", "שנים"]) ∧
    (overturns true true = false ∧ overturns false c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (d : Bool) :
    (inPassage «ulla» = true ∧
     (words.drop 32).take 7 = ["ובא", "אחד", "ואמר", "לא", "מת", "לא", "תצא"]) ∧
    (mayMarry true d = true ∧ mayMarry false true = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.UllaOneWitnessAsTwo
