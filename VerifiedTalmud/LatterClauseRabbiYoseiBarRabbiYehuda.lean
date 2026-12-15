import VerifiedTalmud.Catalog
/-! 7b:11. The first clause is then the Rabbis’. The first flag says the latter clause is Rabbi Yosei’s, the second that the clauses differ in author. Abaye’s reading needs the first clause to agree with Rabbi Yosei; if it is the Rabbis’, he is refuted. The first flag says Abaye’s reading requires it, the second that the first clause is the Rabbis’. -/
namespace Talmud.LatterClauseRabbiYoseiBarRabbiYehuda
open Catalog

def words : List String := ["ל\"א", "והא", "מדסיפא", "רבי", "יוסי", "בר'", "יהודה", "היא", "רישא", "רבנן", "תיובתא", "דאביי", "תיובתא"]

abbrev firstIsRabbis (latterIsYosei clausesDiffer : Bool) : Bool := latterIsYosei && clausesDiffer
abbrev abayeRefuted (abayeAssigns firstRabbis : Bool) : Bool := abayeAssigns && firstRabbis

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 4).take 3 = ["יוסי", "בר'", "יהודה"]) else
  if p = «abaye» then decide ((words.drop 10).take 2 = ["תיובתא", "דאביי"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 2).take 8 = ["מדסיפא", "רבי", "יוסי", "בר'", "יהודה", "היא", "רישא", "רבנן"]) ∧
    (firstIsRabbis true true = true ∧ firstIsRabbis l false = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 10).take 3 = ["תיובתא", "דאביי", "תיובתא"]) ∧
    (abayeRefuted true true = true ∧ abayeRefuted a false = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.LatterClauseRabbiYoseiBarRabbiYehuda
