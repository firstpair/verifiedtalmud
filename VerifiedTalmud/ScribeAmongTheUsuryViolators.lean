import VerifiedTalmud.Catalog
/-! 75b:4–5. Lender, borrower, guarantor and witnesses are four; the Rabbis add the scribe. Only when he does not usually greet him first; the first flag marks the debt. -/
namespace Talmud.ScribeAmongTheUsuryViolators
open Catalog

def paragraph4 : List String := ["ואלו", "עוברין", "בלא", "תעשה", "המלוה", "והלוה", "והערב", "והעדים", "וחכמים", "אומרים", "אף", "הסופר", "עוברים", "משום", "(ויקרא", "כה,", "לז)", "לא", "תתן", "ומשום", "(ויקרא", "כה,", "לו)", "אל", "תקח", "מאתו", "ומשום", "(שמות", "כב,", "כד)", "לא", "תהיה", "לו", "כנושה", "ומשום", "(שמות", "כב,", "כד)", "ולא", "תשימון", "עליו", "נשך", "ומשום", "(ויקרא", "יט,", "יד)", "ולפני", "עור", "לא", "תתן", "מכשול", "ויראת", "מאלהיך", "אני", "ה'"]
def paragraph5 : List String := ["גמ׳", "תניא", "ר\"ש", "בן", "יוחי", "אומר", "מנין", "לנושה", "בחבירו", "מנה", "ואינו", "רגיל", "להקדים", "לו", "שלום", "שאסור", "להקדים", "לו", "שלום", "ת\"ל", "(דברים", "כג,", "כ)", "נשך", "כל", "דבר", "אשר", "ישך", "אפילו", "דיבור", "אסור"]

def words : List String := paragraph4 ++ paragraph5
abbrev violators (scribeCounts : Bool) : Nat := if scribeCounts then 5 else 4
abbrev greetForbidden (owesMoney usuallyGreets : Bool) := owesMoney && !usuallyGreets

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 58).take 3 = ["בן", "יוחי", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 4).take 4 = ["המלוה", "והלוה", "והערב", "והעדים"]) ∧
    (violators false = 4 ∧ violators true = 5) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (u : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 65).take 5 = ["ואינו", "רגיל", "להקדים", "לו", "שלום"]) ∧
    (greetForbidden true u = !u) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.ScribeAmongTheUsuryViolators
