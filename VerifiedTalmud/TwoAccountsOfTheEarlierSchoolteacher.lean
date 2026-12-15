import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 3b:11–12. Isaiah is the verse citation. Delegation tracks whether someone else taught the children during that period. The first answer names Metatron for the earlier period. The second combines both activities. -/
namespace Talmud.TwoAccountsOfTheEarlierSchoolteacher
open Catalog

def paragraph11 : List String := ["ברביעיות", "מאי", "עביד", "יושב", "ומלמד", "תינוקות", "של", "בית", "רבן", "תורה", "שנאמר", "(ישעיהו", "כח,", "ט)", "את", "מי", "יורה", "דעה", "ואת", "מי", "יבין", "שמועה", "גמולי", "מחלב", "עתיקי", "משדים", "למי", "יורה", "דעה", "ולמי", "יבין", "שמועה", "לגמולי", "מחלב", "ולעתיקי", "משדים"]
def paragraph12 : List String := ["ומעיקרא", "מאן", "הוה", "מיגמר", "להו", "איבעית", "אימא", "מיטטרון", "ואיבעית", "אימא", "הא", "והא", "עביד"]

def words : List String := paragraph11 ++ paragraph12
abbrev citation := «isaiah»
abbrev alternative := «metatron»
abbrev delegated (earlier firstAnswer : Bool) := earlier && firstAnswer

def inPassage (p : Person) : Bool :=
  if p = «isaiah» then decide ((words.drop 11).take 1 = ["(ישעיהו"]) else
  if p = «metatron» then decide ((words.drop 43).take 1 = ["מיטטרון"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «isaiah» = true ∧
     inPassage «metatron» = true ∧
     (words.drop 3).take 7 = ["יושב", "ומלמד", "תינוקות", "של", "בית", "רבן", "תורה"] ∧
     (words.drop 36).take 5 = ["ומעיקרא", "מאן", "הוה", "מיגמר", "להו"]) ∧
    (citation = «isaiah» ∧ delegated false a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (e : Bool) :
    (inPassage «isaiah» = true ∧
     inPassage «metatron» = true ∧
     (words.drop 41).take 8 = ["איבעית", "אימא", "מיטטרון", "ואיבעית", "אימא", "הא", "והא", "עביד"]) ∧
    (alternative = «metatron» ∧ (delegated e true ≠ delegated e false ↔ e = true)) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.TwoAccountsOfTheEarlierSchoolteacher
