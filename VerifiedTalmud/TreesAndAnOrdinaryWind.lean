import VerifiedTalmud.Catalog
/-! 24b:13. Treat a firm base as necessary. For the moving parts allow either inherent rigidity or effective tying. This tests the stated reconciliation with Rav Aḥa bar Yaakov’s ordinary wind rule. Assume dimensions adequate. Even with a stable base there are two instances with the same flexibility and different results, depending on reinforcement. -/
namespace Talmud.TreesAndAnOrdinaryWind
open Catalog

def words : List String := ["ת\"ש", "היה", "שם", "אילן", "או", "גדר", "או", "מחיצת", "הקנים", "נידון", "משום", "דיומד", "התם", "נמי", "משום", "דעביד", "ליה", "בהוצא", "ודפנא"]
def context24bp10 : List String := ["גמ׳", "אמר", "רב", "אחא", "בר", "יעקב", "כל", "מחיצה", "שאינה", "יכולה", "לעמוד", "ברוח", "מצויה", "אינה", "מחיצה"]
def context24bp11 : List String := ["תנן", "העושה", "סוכתו", "בין", "האילנות", "והאילנות", "דפנות", "לה", "כשרה", "והא", "קאזיל", "ואתי", "הכא", "במאי", "עסקינן", "בקשין"]
def context24bp12 : List String := ["והאיכא", "נופו", "דעביד", "ליה", "בהוצא", "ודפנא", "אי", "הכי", "מאי", "למימרא", "מהו", "דתימא", "ניגזר", "דלמא", "אתי", "לאשתמושי", "באילן", "קמ\"ל"]


def stable (base firm tied : Bool) := base && (firm || tied)

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-yaakov» then decide ((context24bp10.drop 1).take 5 = ["אמר", "רב", "אחא", "בר", "יעקב"]) else
  false

theorem reinforcedBranches (b f : Bool) :
    (inPassage «rav-aha-b-yaakov» = true ∧
     (context24bp10.drop 8).take 5 = ["שאינה", "יכולה", "לעמוד", "ברוח", "מצויה"] ∧
     (context24bp11.drop 12).take 4 = ["הכא", "במאי", "עסקינן", "בקשין"] ∧
     (context24bp12.drop 2).take 4 = ["דעביד", "ליה", "בהוצא", "ודפנא"] ∧
     (words.drop 1).take 8 = ["היה", "שם", "אילן", "או", "גדר", "או", "מחיצת", "הקנים"] ∧
     (words.drop 12).take 7 = ["התם", "נמי", "משום", "דעביד", "ליה", "בהוצא", "ודפנא"]) ∧
    (stable b f true ≠ stable b f false ↔ b = true ∧ f = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases f <;> decide

theorem cornerPost (tied : Bool) :
    (inPassage «rav-aha-b-yaakov» = true ∧
     (context24bp10.drop 8).take 5 = ["שאינה", "יכולה", "לעמוד", "ברוח", "מצויה"] ∧
     (words.drop 9).take 3 = ["נידון", "משום", "דיומד"]) ∧
    (stable true false tied ≠ stable true false (!tied)) := by
  refine ⟨by decide, ?_⟩
  cases tied <;> decide

end Talmud.TreesAndAnOrdinaryWind
