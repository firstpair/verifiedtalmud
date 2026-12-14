import VerifiedTalmud.Catalog
/-! 33a:15–16. The four exempted payments are those other than the damage itself; five is the full list for a person who injures. The first flag marks a human assailant as against an ox, the second an injury to a person. -/
namespace Talmud.OxExemptFromFourPayments
open Catalog

def paragraph15 : List String := ["ורבנן", "זה", "למה", "לי", "לפוטרו", "מארבעה", "דברים"]
def paragraph16 : List String := ["ורבי", "עקיבא", "לפוטרו", "מארבעה", "דברים", "מנא", "ליה", "נפקא", "ליה", "(ויקרא", "כד,", "יט)", "מאיש", "כי", "יתן", "מום", "בעמיתו", "איש", "בעמיתו", "ולא", "שור", "בעמיתו"]

def words : List String := paragraph15 ++ paragraph16
abbrev paysFour (man injuresPerson : Bool) := man && injuresPerson

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 7).take 2 = ["ורבי", "עקיבא"]) else
  false

theorem textualCase (total exempt : Nat) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 4).take 3 = ["לפוטרו", "מארבעה", "דברים"]) ∧
    (total = 5 → exempt = 4 → total - exempt = 1) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (m p : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 24).take 5 = ["איש", "בעמיתו", "ולא", "שור", "בעמיתו"]) ∧
    (paysFour m p = true ↔ m = true ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases p <;> decide

end Talmud.OxExemptFromFourPayments
