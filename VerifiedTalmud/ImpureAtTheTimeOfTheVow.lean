import VerifiedTalmud.Catalog
/-! 17a:7, 17a:8. In Mar bar Rav Ashi’s reformulation distinguish how one resumes the count from liability for a violation. Projection to the seventh-day rule discards the distinction. The explicit liability clause refutes Reish Lakish’s negative answer under this version. Treat the specified breaches and the ordinary conditions for liability as given. -/
namespace Talmud.ImpureAtTheTimeOfTheVow
open Catalog

def paragraph7 : List String := ["אבל", "לענין", "מלקות", "מאי", "זה", "לוקה", "וזה", "אינו", "לוקה", "ליתנייה", "בתקנתיה", "קא", "מיירי", "בקלקוליה", "לא", "קא", "מיירי"]
def paragraph8 : List String := ["תא", "שמע", "מי", "שהיה", "טמא", "ונזר", "אסור", "לגלח", "ולשתות", "יין", "ואם", "גילח", "ושתה", "יין", "ונטמא", "למתים", "הרי", "זה", "סופג", "את", "הארבעים", "תיובתא"]
def context17ap3 : List String := ["אמר", "מר", "בר", "רב", "אשי", "מיחל", "כ\"ע", "לא", "פליגי", "דחיילא", "אלא", "כי", "פליגי", "למלקי", "רבי", "יוחנן", "סבר", "כיון", "דחיילא", "לקי", "ור\"ל", "סבר", "לא", "לקי", "וחיילא"]
def context17ap6 : List String := ["ת\"ש", "אין", "בין", "טמא", "שנזר", "לנזיר", "טהור", "שנטמא", "אלא", "שטמא", "שנזר", "שביעי", "שלו", "עולה", "לו", "מן", "המנין", "ונזיר", "טהור", "שנטמא", "אין", "שביעי", "שלו", "עולה", "לו", "מן", "המנין", "הא", "למלקות", "זה", "וזה", "שוין", "א\"ל", "לא", "לתגלחת", "זה", "וזה", "שוין"]
def words : List String := paragraph7 ++ paragraph8

def account (liable : Bool) := (true, liable)
def comparison (seventhCounts liable : Bool) := (seventhCounts, liable)

def inPassage (p : Person) : Bool :=
  if p = «mar-b-rav-ashi» then decide ((context17ap3.drop 0).take 5 = ["אמר", "מר", "בר", "רב", "אשי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context17ap3.drop 14).take 2 = ["רבי", "יוחנן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((context17ap3.drop 20).take 5 = ["ור\"ל", "סבר", "לא", "לקי", "וחיילא"]) else
  false

theorem scope (d : Bool) :
    (inPassage «mar-b-rav-ashi» = true ∧
     (context17ap6.drop 11).take 6 = ["שביעי", "שלו", "עולה", "לו", "מן", "המנין"] ∧
     (words.drop 10).take 7 = ["בתקנתיה", "קא", "מיירי", "בקלקוליה", "לא", "קא", "מיירי"]) ∧
    ((comparison d true).1 = (comparison d false).1 ∧ comparison d true ≠ comparison d false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem explicitRuling (a : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 19).take 8 = ["מי", "שהיה", "טמא", "ונזר", "אסור", "לגלח", "ולשתות", "יין"] ∧
     (words.drop 33).take 6 = ["הרי", "זה", "סופג", "את", "הארבעים", "תיובתא"]) ∧
    (account a = (true,true) ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.ImpureAtTheTimeOfTheVow
