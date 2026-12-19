import VerifiedTalmud.Catalog
/-! 63a:7–13. Entire burning and atonement for offenses involving excision distinguish the first two. The guilt offering avoids both particular objections, yet every proposed source has a blood rite absent in the meal case. The second argument concerns the southwest corner. The teaching at 63a:6 permits taking the handful throughout the courtyard, removing a distinct restriction suggested by the adjacent presentation clause. -/
namespace Talmud.NorthAndThePresentationCorner
open Catalog

def paragraph7 : List String := ["סלקא", "דעתך", "אמינא", "הואיל", "ועולה", "קדשי", "קדשים", "ומנחה", "קדשי", "קדשים", "מה", "עולה", "טעונה", "צפון", "אף", "מנחה", "טעונה", "צפון"]
def paragraph8 : List String := ["מה", "לעולה", "שכן", "כליל"]
def paragraph9 : List String := ["מחטאת", "מה", "לחטאת", "שכן", "מכפרת", "על", "חייבי", "כריתות"]
def paragraph10 : List String := ["מאשם", "מה", "לאשם", "שכן", "מיני", "דמים"]
def paragraph11 : List String := ["מכולהו", "מה", "לכולהו", "שכן", "מיני", "דמים"]
def paragraph12 : List String := ["אלא", "איצטריך", "סד\"א", "הואיל", "וכתיב", "(ויקרא", "ב,", "ח)", "והגישה", "אל", "המזבח", "(ויקרא", "ו,", "ח)", "והרים", "ממנו", "בקומצו"]
def paragraph13 : List String := ["מה", "הגשה", "בקרן", "מערבית", "דרומית", "אף", "קמיצה", "בקרן", "מערבית", "דרומית", "קא", "משמע", "לן"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13
def context63ap6 : List String := ["איכא", "דאמרי", "הוא", "מותיב", "לה", "והוא", "מפרק", "לה", "איכא", "דאמרי", "א\"ל", "ר'", "עקיבא", "לר'", "ירמיה", "בר", "תחליפא", "אסברא", "לך", "לא", "נצרכא", "אלא", "להכשיר", "כל", "העזרה", "כולה"]
inductive SourceKind where
  | burnt | sin | guilt | meal
  deriving DecidableEq
def blood (s : SourceKind) := s != .meal
def individual (s : SourceKind) := s == .burnt || s == .sin
def possible (inside southwest linked : Bool) := inside && (!linked || southwest)

theorem textualCase (s : SourceKind) :
    ((words.drop 10).take 8 = ["מה", "עולה", "טעונה", "צפון", "אף", "מנחה", "טעונה", "צפון"] ∧
     (words.drop 18).take 4 = ["מה", "לעולה", "שכן", "כליל"] ∧
     (words.drop 23).take 7 = ["מה", "לחטאת", "שכן", "מכפרת", "על", "חייבי", "כריתות"] ∧
     (words.drop 31).take 5 = ["מה", "לאשם", "שכן", "מיני", "דמים"] ∧
     (words.drop 36).take 6 = ["מכולהו", "מה", "לכולהו", "שכן", "מיני", "דמים"]) ∧
    ((blood s = true ∧ individual s = false ↔ s = .guilt) ∧ (blood s = false ↔ s = .meal)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (inside corner : Bool) :
    ((words.drop 50).take 3 = ["והגישה", "אל", "המזבח"] ∧
     (words.drop 56).take 3 = ["והרים", "ממנו", "בקומצו"] ∧
     (words.drop 59).take 13 = ["מה", "הגשה", "בקרן", "מערבית", "דרומית", "אף", "קמיצה", "בקרן", "מערבית", "דרומית", "קא", "משמע", "לן"]) ∧
    (((context63ap6.drop 22).take 4 = ["להכשיר", "כל", "העזרה", "כולה"]) ∧ (possible inside corner true ≠ possible inside corner false ↔ inside = true ∧ corner = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases inside <;> cases corner <;> decide

end Talmud.NorthAndThePresentationCorner
