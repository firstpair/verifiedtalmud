import VerifiedTalmud.Catalog
/-! 49b:1–2. Compare only the two fats named, on the small intestines and on the maw. Each view is modeled as adding exactly one of them. The contrasting teaching lists a membrane that peels, and then adds a covering layer. -/
namespace Talmud.FatOnIntestinesDispute
open Catalog

def paragraph1 : List String := ["וגו'", "להביא", "חלב", "שעל", "גבי", "הדקין", "דברי", "רבי", "ישמעאל", "ר'", "עקיבא", "אומר", "להביא", "חלב", "שע\"ג", "הקבה"]
def paragraph2 : List String := ["ורמינהי", "את", "החלב", "אשר", "על", "הקרב", "ר\"ש", "אומר", "מה", "חלב", "המכסה", "את", "הקרב", "קרום", "ונקלף", "אף", "כל", "קרום", "ונקלף", "ר\"ע", "אומר", "מה", "חלב", "המכסה", "את", "הקרב", "תותב", "קרום", "ונקלף", "אף", "כל", "תותב", "קרום", "ונקלף"]

def words : List String := paragraph1 ++ paragraph2
abbrev includes (ishmaelView intestines : Bool) := if ishmaelView then intestines else !intestines
abbrev shimonTest (membrane peels : Bool) := membrane && peels
abbrev akivaTest (layer membrane peels : Bool) := layer && membrane && peels

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 8).take 1 = ["ישמעאל"]) else
  if p = «rabbi-akiva» then decide ((words.drop 10).take 3 = ["עקיבא", "אומר", "להביא"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 1).take 8 = ["להביא", "חלב", "שעל", "גבי", "הדקין", "דברי", "רבי", "ישמעאל"]) ∧
    (includes true i ≠ includes false i) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (l m p : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 29).take 2 = ["קרום", "ונקלף"] ∧
     (words.drop 42).take 3 = ["תותב", "קרום", "ונקלף"]) ∧
    (akivaTest l m p = true → shimonTest m p = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases m <;> cases p <;> decide

end Talmud.FatOnIntestinesDispute
