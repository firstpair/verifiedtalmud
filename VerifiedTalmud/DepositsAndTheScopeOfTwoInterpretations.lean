import VerifiedTalmud.Catalog
/-! 117b:16–20. Follow the baraita’s attribution to the tanna Rabbi Elazar. Deposit represents movable property of intrinsic value. Use the stated assimilation to land and exclusion of documents without intrinsic value. -/
namespace Talmud.DepositsAndTheScopeOfTwoInterpretations
open Catalog

def paragraph16 : List String := ["במאי", "קא", "מיפלגי", "ר\"א", "דרש", "ריבויי", "ומיעוטי", "(ויקרא", "ה,", "כא)", "וכחש", "בעמיתו", "ריבוי", "בפקדון", "מיעט", "(ויקרא", "ה,", "כד)", "כל", "אשר", "ישבע", "עליו", "לשקר", "חזר", "וריבה"]
def paragraph17 : List String := ["ריבה", "ומיעט", "וריבה", "ריבה", "הכל", "ומאי", "רבי", "רבי", "כל", "מילי"]
def paragraph18 : List String := ["ומאי", "מיעט", "מיעט", "שטרות"]
def paragraph19 : List String := ["ורבנן", "דרשי", "כללי", "ופרטי", "וכחש", "כלל", "בפקדון", "פרט", "או", "מכל", "חזר", "וכלל", "כלל", "ופרט", "וכלל", "אי", "אתה", "דן", "אלא", "כעין", "הפרט"]
def paragraph20 : List String := ["מה", "הפרט", "דבר", "המיטלטל", "וגופו", "ממון", "אף", "כל", "דבר", "המיטלטל", "וגופו", "ממון", "יצאו", "קרקעות", "שאין", "מטלטלין", "יצאו", "עבדים", "שהוקשו", "לקרקעות", "יצאו", "שטרות", "שאע\"פ", "שמטלטלין", "אין", "גופן", "ממון"]

def words : List String := paragraph16 ++ paragraph17 ++ paragraph18 ++ paragraph19 ++ paragraph20
inductive Asset where | deposit | land | servant | document deriving DecidableEq
abbrev broad (x : Asset) := decide (x ≠ .document)
abbrev narrow (x : Asset) := decide (x = .deposit)
abbrev exponent := «rabbi-elazar-b-shamua»

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-shamua» then decide ((words.drop 3).take 1 = ["ר\"א"]) else
  false

theorem textualCase (x : Asset) :
    (inPassage «rabbi-elazar-b-shamua» = true ∧
     (words.drop 3).take 4 = ["ר\"א", "דרש", "ריבויי", "ומיעוטי"] ∧
     (words.drop 35).take 4 = ["ומאי", "מיעט", "מיעט", "שטרות"]) ∧
    (exponent = «rabbi-elazar-b-shamua» ∧ (broad x = true ↔ x ∈ [Asset.deposit,.land,.servant])) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (x : Asset) :
    (inPassage «rabbi-elazar-b-shamua» = true ∧
     (words.drop 39).take 4 = ["ורבנן", "דרשי", "כללי", "ופרטי"] ∧
     (words.drop 72).take 10 = ["יצאו", "קרקעות", "שאין", "מטלטלין", "יצאו", "עבדים", "שהוקשו", "לקרקעות", "יצאו", "שטרות"]) ∧
    (broad x ≠ narrow x ↔ x = .land ∨ x = .servant) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.DepositsAndTheScopeOfTwoInterpretations
