import VerifiedTalmud.Catalog
/-! 49b:1–2. The first discussion concerns the daily prayer. The second concerns the local meaning of a vow. -/
namespace Talmud.TheSickAndTheBabylonianMeal
open Catalog

def paragraph1 : List String := ["כמאן", "מצלינן", "על", "קצירי", "ועל", "מריעי", "[כמאן", "כר'", "יוסי]", "מדאמר", "קצירי", "ומריעי", "שמע", "מינה", "קצירי", "קצירי", "ממש", "מריעי", "רבנן:"]
def paragraph2 : List String := ["ומותר", "בעבה:", "מתני'", "דלא", "כבבלאי", "דאמר", "ר'", "זירא", "בבלאי", "טפשאי", "דאכלי", "לחמא", "בלחמא"]

def words : List String := paragraph1 ++ paragraph2
abbrev prayed2071 (ill scholar : Bool) := ill || scholar
abbrev excluded2071 (thick babylon : Bool) := !thick || babylon

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 7).take 2 = ["כר'", "יוסי]"]) else
  if p = «rav-zera» then decide ((words.drop 25).take 2 = ["ר'", "זירא"]) else
  false

theorem textualCase (i s : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 1).take 5 = ["מצלינן", "על", "קצירי", "ועל", "מריעי"] ∧
     (words.drop 14).take 5 = ["קצירי", "קצירי", "ממש", "מריעי", "רבנן:"]) ∧
    (prayed2071 i s ≠ i ↔ i = false ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases s <;> decide

theorem consequence (t : Bool) :
    (inPassage «rav-zera» = true ∧
     (words.drop 19).take 2 = ["ומותר", "בעבה:"] ∧
     (words.drop 24).take 8 = ["דאמר", "ר'", "זירא", "בבלאי", "טפשאי", "דאכלי", "לחמא", "בלחמא"]) ∧
    (excluded2071 t true ≠ excluded2071 t false ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.TheSickAndTheBabylonianMeal
