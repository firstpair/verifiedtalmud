import VerifiedTalmud.Catalog
/-! 42b:13. The flags mark abundant excrement and an ordinary amount of food eaten. Rav Mari (taken as Rav Mari bar Raḥel, the catalog’s plain Rav Mari) infers that abundant excrement signals illness of the intestines. One who shows this sign should tend to himself medically; without the sign there is no such call. -/
namespace Talmud.AbundantExcrementSignalsIllness
open Catalog

def words : List String := ["אמר", "רב", "מרי", "שמע", "מינה", "האי", "מאן", "דנפיש", "זיבליה", "חולי", "מעיים", "הוא", "למאי", "נפקא", "מינה", "ליטרח", "בנפשיה"]

abbrev intestinalIll (abundant normalFood : Bool) : Bool := abundant && normalFood
abbrev shouldTreat (abundant normalFood : Bool) : Bool := intestinalIll abundant normalFood

def inPassage (p : Person) : Bool :=
  if p = «rav-mari-b-rachel» then decide ((words.drop 1).take 2 = ["רב", "מרי"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rav-mari-b-rachel» = true ∧
     (words.drop 5).take 7 = ["האי", "מאן", "דנפיש", "זיבליה", "חולי", "מעיים", "הוא"]) ∧
    (intestinalIll true true = true ∧ intestinalIll false n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (a : Bool) :
    (inPassage «rav-mari-b-rachel» = true ∧
     (words.drop 15).take 2 = ["ליטרח", "בנפשיה"]) ∧
    (shouldTreat true true = true ∧ shouldTreat a false = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.AbundantExcrementSignalsIllness
