import VerifiedTalmud.Catalog
/-! 18b:6. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.TwoMeaningsOfApproach
open Catalog

def words : List String := ["אשכחן", "עשה", "לא", "תעשה", "מנלן", "אמר", "רב", "פפא", "אמר", "קרא", "לא", "תקרב", "לא", "תקרב", "נמי", "לא", "תפרוש", "הוא", "דכתיב", "(ישעיהו", "סה,", "ה)", "האומרים", "קרב", "אליך", "אל", "תגש", "בי", "כי", "קדשתיך"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rav-pappa» then atWords ["רב", "פפא"] else
  []

theorem prohibition :
    witness «rav-pappa» = [6] ∧
    atWords ["לא", "תעשה", "מנלן"] = [2] ∧
    atWords ["לא", "תקרב"] = [10, 12] := by decide

theorem gloss :
    witness «rav-pappa» = [6] ∧
    atWords ["לא", "תקרב", "נמי", "לא", "תפרוש"] = [12] ∧
    atWords ["(ישעיהו", "סה,", "ה)"] = [19] ∧
    atWords ["קרב", "אליך", "אל", "תגש", "בי"] = [23] := by decide

end Talmud.TwoMeaningsOfApproach
