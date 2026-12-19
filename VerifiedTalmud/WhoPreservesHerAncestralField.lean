import VerifiedTalmud.Catalog
/-! 25b:10. Rabbi Zeira contrasts the husband’s succession with the son’s right to expected property like property already held. Model these as competing reasons for which redemption preserves the field. Both proposals have support on the premises of the dilemma. Two priority choices give different supported outcomes. The text leaves the selection unresolved. -/
namespace Talmud.WhoPreservesHerAncestralField
open Catalog

def words : List String := ["בעי", "ר'", "זירא", "אשה", "מי", "מעמיד", "לה", "שדה", "בעל", "מוקים", "לה", "שכן", "יורשה", "א\"ד", "בן", "מוקים", "לה", "שכן", "נוטל", "בראוי", "כבמוחזק", "תיקו"]

inductive Candidate where
  | husband | son
  deriving DecidableEq
def selectHeir (byExpectancy : Bool) : Candidate := if byExpectancy then .son else .husband
def supported (inheritance expectancy : Bool) (c : Candidate) :=
  match c with
  | .husband => inheritance
  | .son => expectancy

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 1).take 2 = ["ר'", "זירא"]) else
  false

theorem textualCase (h s : Bool) :
    (inPassage «rav-zera» = true ∧
     (words.drop 3).take 10 = ["אשה", "מי", "מעמיד", "לה", "שדה", "בעל", "מוקים", "לה", "שכן", "יורשה"] ∧
     (words.drop 14).take 7 = ["בן", "מוקים", "לה", "שכן", "נוטל", "בראוי", "כבמוחזק"]) ∧
    ((supported h s .husband = supported h s .son) ↔ h = s) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases s <;> decide

theorem consequence  :
    (inPassage «rav-zera» = true ∧
     (words.drop 13).take 9 = ["א\"ד", "בן", "מוקים", "לה", "שכן", "נוטל", "בראוי", "כבמוחזק", "תיקו"]) ∧
    (supported true true (selectHeir false) = true ∧ supported true true (selectHeir true) = true ∧ selectHeir false ≠ selectHeir true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhoPreservesHerAncestralField
