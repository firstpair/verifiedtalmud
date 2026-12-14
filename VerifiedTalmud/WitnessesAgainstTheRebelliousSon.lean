import VerifiedTalmud.Catalog
/-! 86b:6–9. The first flag marks the first pair of witnesses and the second that they could say they came only to have him flogged. Rabbi Yoḥanan agrees they are not killed. The last witnesses, whose testimony completes the case, are killed if refuted; the first flag marks the first pair. -/
namespace Talmud.WitnessesAgainstTheRebelliousSon
open Catalog

def paragraph6 : List String := ["ומודה", "רבי", "יוחנן", "בעדים", "הראשונים", "של", "בן", "סורר", "ומורה", "שהוזמו", "שאין", "נהרגין", "מתוך", "שיכולין", "לומר", "להלקותו", "באנו"]
def paragraph7 : List String := ["אמר", "אביי", "הכל", "מודים", "בבן", "סורר", "ומורה", "והכל", "מודים", "בבן", "סורר", "ומורה", "ומחלוקת", "בבן", "סורר", "ומורה"]
def paragraph8 : List String := ["הכל", "מודים", "בבן", "סורר", "ומורה", "בעדים", "הראשונים", "שאין", "נהרגין", "מתוך", "שיכולין", "לומר", "להלקותו", "באנו"]
def paragraph9 : List String := ["והכל", "מודים", "בבן", "סורר", "ומורה", "בעדים", "אחרונים", "שנהרגים", "מתוך", "שעדים", "הראשונים", "יכולין", "לומר", "להלקותו", "באנו", "והני", "כוליה", "דבר", "קא", "עבדי", "ליה"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9
abbrev killedIfRefuted (firstPair couldSayFlogging : Bool) := !(firstPair && couldSayFlogging)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 3 = ["ומודה", "רבי", "יוחנן"]) else
  if p = «abaye» then decide ((words.drop 17).take 2 = ["אמר", "אביי"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 12).take 5 = ["מתוך", "שיכולין", "לומר", "להלקותו", "באנו"]) ∧
    (killedIfRefuted true true = false ∧ killedIfRefuted false c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 47).take 8 = ["והכל", "מודים", "בבן", "סורר", "ומורה", "בעדים", "אחרונים", "שנהרגים"]) ∧
    (killedIfRefuted false true = true ∧ killedIfRefuted f false = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.WitnessesAgainstTheRebelliousSon
