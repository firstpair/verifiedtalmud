import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 24b:11–16. Rava son of Rabba raises the inclusive oath. In the first reply the relevant sanctity arises at birth, distinct from voluntary consecration. Compare with the alternative test of release. In this three-case comparison release is available for an oath and ordinary consecration. The examples leave the two filters observationally identical. No equivalence for other prohibitions is inferred. -/
namespace Talmud.TwoReasonsForOmittingTheOath
open Catalog

def paragraph11 : List String := ["כי", "קתני", "איסור", "הבא", "מאליו", "איסור", "הבא", "מעצמו", "לא", "קתני"]
def paragraph12 : List String := ["והרי", "הקדש"]
def paragraph13 : List String := ["בבכור", "דקדושתו", "מרחם"]
def paragraph14 : List String := ["איבעית", "אימא", "כי", "קתני", "מידי", "דלית", "ליה", "שאלה", "שבועה", "דאית", "ליה", "שאלה", "לא", "קתני"]
def paragraph15 : List String := ["הרי", "הקדש"]
def paragraph16 : List String := ["הא", "אוקמינן", "בבכור"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16
def context24bp8 : List String := ["מתיב", "רבא", "בריה", "דרבה", "יש", "אוכל", "אכילה", "אחת", "וחייב", "עליה", "ארבע", "חטאות", "ואשם", "אחד", "ואלו", "הן", "טמא", "שאכל", "חלב", "והוא", "נותר", "מן", "המוקדשין", "ביוה\"כ"]
def context24bp10 : List String := ["ואם", "איתא", "משכחת", "לה", "חמש", "כגון", "שאמר", "שבועה", "שלא", "אוכל", "תמרים", "וחלב", "מיגו", "דחייל", "אתמרים", "חיילא", "נמי", "אחלב"]
inductive Case where
  | oath | firstborn | consecrated
  deriving DecidableEq
def automatic (c : Case) := c == .firstborn
def dissoluble (c : Case) := c != .firstborn
def lists (firstTest : Bool) (c : Case) := if firstTest then automatic c else !dissoluble c
def inPassage (p : Person) : Bool :=
  if p = «rava-son-of-rabbah» then decide ((context24bp8.drop 1).take 3 = ["רבא", "בריה", "דרבה"]) else
  false

theorem textualCase (test : Bool) :
    (inPassage «rava-son-of-rabbah» = true ∧
     (words.drop 2).take 8 = ["איסור", "הבא", "מאליו", "איסור", "הבא", "מעצמו", "לא", "קתני"] ∧
     (words.drop 10).take 2 = ["והרי", "הקדש"] ∧
     (words.drop 12).take 3 = ["בבכור", "דקדושתו", "מרחם"]) ∧
    (((context24bp10.drop 12).take 6 = ["מיגו", "דחייל", "אתמרים", "חיילא", "נמי", "אחלב"]) ∧ (lists test .firstborn = true ∧ lists test .oath = false ∧ lists test .consecrated = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases test <;> decide

theorem consequence (c : Case) :
    (inPassage «rava-son-of-rabbah» = true ∧
     (words.drop 19).take 10 = ["מידי", "דלית", "ליה", "שאלה", "שבועה", "דאית", "ליה", "שאלה", "לא", "קתני"] ∧
     (words.drop 29).take 2 = ["הרי", "הקדש"] ∧
     (words.drop 31).take 3 = ["הא", "אוקמינן", "בבכור"]) ∧
    (((context24bp10.drop 12).take 6 = ["מיגו", "דחייל", "אתמרים", "חיילא", "נמי", "אחלב"]) ∧ (lists true c = lists false c)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.TwoReasonsForOmittingTheOath
