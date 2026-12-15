import VerifiedTalmud.Catalog
/-! 4a:11–12. The challenge treats personal participation in the count as necessary. Aaron is a Levite omitted from that count. Apply the class rule only to the Levitical exemption under discussion. -/
namespace Talmud.AaronOutsideTheLeviticalCount
open Catalog

def paragraph11 : List String := ["ואהרן", "שלא", "היה", "באותו", "מנין", "לא", "ליפקע", "דתניא", "למה", "נקוד", "על", "אהרן", "שבחומש", "הפקודים", "שלא", "היה", "באותו", "מנין"]
def paragraph12 : List String := ["אמר", "קרא", "הלוים", "הוקשו", "כל", "הלוים", "זה", "לזה"]

def words : List String := paragraph11 ++ paragraph12
abbrev exempt (classRule levite counted : Bool) := levite && (classRule || counted)

def inPassage (p : Person) : Bool :=
  if p = «aaron» then decide ((words.drop 0).take 1 = ["ואהרן"]) else
  false

theorem textualCase  :
    (inPassage «aaron» = true ∧
     (words.drop 0).take 7 = ["ואהרן", "שלא", "היה", "באותו", "מנין", "לא", "ליפקע"] ∧
     (words.drop 14).take 4 = ["שלא", "היה", "באותו", "מנין"]) ∧
    (exempt false true false = false ∧ exempt false true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (l c : Bool) :
    (inPassage «aaron» = true ∧
     (words.drop 20).take 6 = ["הלוים", "הוקשו", "כל", "הלוים", "זה", "לזה"]) ∧
    (exempt true l c ≠ exempt false l c ↔ l = true ∧ c = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases c <;> decide

end Talmud.AaronOutsideTheLeviticalCount
