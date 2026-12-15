import VerifiedTalmud.Catalog
/-! 8b:19–20. Fix the sighting before the outcome and track retention of the prior presumption alone. Model the proposed proof as requiring both similar language and an applicable subject. -/
namespace Talmud.PresumptionAndTheIsaiahComparison
open Catalog

def paragraph19 : List String := ["ת\"ר", "הרי", "שהיתה", "בחזקת", "מעוברת", "וראתה", "דם", "ואח\"כ", "הפילה", "רוח", "או", "כל", "דבר", "שאינו", "של", "קיימא", "הרי", "היא", "בחזקתה", "ודיה", "שעתה"]
def paragraph20 : List String := ["ואע\"ג", "שאין", "ראיה", "לדבר", "זכר", "לדבר", "שנאמר", "(ישעיהו", "כו,", "יח)", "הרינו", "חלנו", "כמו", "ילדנו", "רוח", "מאי", "זכר", "לדבר", "הרי", "ראיה", "גדולה", "היא", "כי", "כתיב", "האי", "קרא", "בזכרים", "כתיב"]

def words : List String := paragraph19 ++ paragraph20
abbrev retained (presumed _nonviable : Bool) := presumed
abbrev proof (similar sameSubject : Bool) := similar && sameSubject

def inPassage (p : Person) : Bool :=
  if p = «isaiah» then decide ((words.drop 28).take 1 = ["(ישעיהו"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «isaiah» = true ∧
     (words.drop 3).take 4 = ["בחזקת", "מעוברת", "וראתה", "דם"] ∧
     (words.drop 16).take 5 = ["הרי", "היא", "בחזקתה", "ודיה", "שעתה"]) ∧
    (retained true n = true ∧ retained true n = retained true (!n)) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (s : Bool) :
    (inPassage «isaiah» = true ∧
     (words.drop 21).take 6 = ["ואע\"ג", "שאין", "ראיה", "לדבר", "זכר", "לדבר"] ∧
     (words.drop 43).take 6 = ["כי", "כתיב", "האי", "קרא", "בזכרים", "כתיב"]) ∧
    (proof true s = false ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.PresumptionAndTheIsaiahComparison
