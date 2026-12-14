import VerifiedTalmud.Catalog
/-! 22a:7–10. Count the ruling on torn animals and the ruling on mourning as one each. True stands for “the halakha follows Rabban Shimon ben Gamliel” and false for its denial. -/
namespace Talmud.TwoRulingsAndADenial
open Catalog

def paragraph7 : List String := ["גמירי", "חבריה", "דר'", "אבא", "בר", "חייא", "מר'", "אבא", "ומנו", "ר'", "זירא", "ואמרי", "לה", "חבריה", "דר'", "זירא", "מרבי", "זירא", "ומנו", "ר'", "אבא", "בריה", "דר'", "חייא", "בר", "אבא", "א\"ר", "יוחנן", "הלכה", "כרבי", "שמעון", "בן", "גמליאל", "בטריפות", "והלכה", "כרבי", "שמעון", "באבל"]
def paragraph8 : List String := ["כרבי", "שמעון", "באבל", "הא", "דאמרן", "כרשב\"ג", "בטריפות", "דתנן", "בני", "מעים", "שניקבו", "וליחה", "סותמתן", "כשרה", "דברי", "רשב\"ג"]
def paragraph9 : List String := ["מאי", "ליחה", "אמר", "רב", "כהנא", "שירקא", "דמעיא", "דנפיק", "אגב", "דוחקא", "אמר", "מאן", "דהוא", "איזכי", "ואסיק", "ואגמרא", "לשמעתא", "מפומיה", "דמריה"]
def paragraph10 : List String := ["כי", "סליק", "אשכחיה", "לר'", "אבא", "בריה", "דרבי", "חייא", "בר", "אבא", "א\"ל", "אמר", "מר", "הלכה", "כרשב\"ג", "בטריפות", "א\"ל", "אנא", "אין", "הלכה", "אמרי"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10
abbrev agree (firstReport secondReport : Bool) := firstReport == secondReport

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abba-b-r-hiyya-b-abba» then decide ((words.drop 77).take 6 = ["אבא", "בריה", "דרבי", "חייא", "בר", "אבא"]) else
  if p = «rav-zera» then decide ((words.drop 10).take 1 = ["זירא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 27).take 1 = ["יוחנן"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 30).take 3 = ["שמעון", "בן", "גמליאל"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 35).take 3 = ["כרבי", "שמעון", "באבל"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rabbi-abba-b-r-hiyya-b-abba» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 28).take 10 = ["הלכה", "כרבי", "שמעון", "בן", "גמליאל", "בטריפות", "והלכה", "כרבי", "שמעון", "באבל"]) ∧
    (a = 1 → b = 1 → a + b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence  :
    (inPassage «rabbi-abba-b-r-hiyya-b-abba» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 90).take 4 = ["אנא", "אין", "הלכה", "אמרי"]) ∧
    (agree true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoRulingsAndADenial
