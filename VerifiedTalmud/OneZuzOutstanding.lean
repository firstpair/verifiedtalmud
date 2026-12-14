import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 77b:19–20. This follows the report of Avimi of Hagronya in Rava’s name, that one zuz is like many. The model treats any outstanding balance alike. A true flag marks the case of one who sells his field. The contrary report is raised by Rav Aḥa son of Rav Yosef. -/
namespace Talmud.OneZuzOutstanding
open Catalog

def paragraph19 : List String := ["ההוא", "גברא", "דזבין", "ליה", "חמרא", "לחבריה", "ופש", "ליה", "חד", "זוזא", "וקא", "עייל", "ונפיק", "אזוזא", "יתיב", "רב", "אשי", "וקא", "מעיין", "בה", "כי", "האי", "גוונא", "מאי", "קני", "או", "לא", "קני", "אמר", "ליה", "רב", "מרדכי", "לרב", "אשי", "הכי", "אמר", "אבימי", "מהגרוניא", "משמיה", "דרבא", "זוזא", "כזוזי", "דמי", "ולא", "קני"]
def paragraph20 : List String := ["אמר", "ליה", "רב", "אחא", "בריה", "דרב", "יוסף", "לרב", "אשי", "והא", "אמרינן", "משמיה", "דרבא", "קני", "אמר", "ליה", "תתרגם", "שמעתיך", "במוכר", "שדהו"]

def words : List String := paragraph19 ++ paragraph20
def acquires (owed : Nat) := owed = 0
abbrev reportApplies (sellerOfField : Bool) := sellerOfField

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 15).take 2 = ["רב", "אשי"]) else
  if p = «rav-mordekhai» then decide ((words.drop 31).take 1 = ["מרדכי"]) else
  if p = «avimi-of-hagronya» then decide ((words.drop 36).take 2 = ["אבימי", "מהגרוניא"]) else
  if p = «rava» then decide ((words.drop 38).take 2 = ["משמיה", "דרבא"]) else
  false

theorem textualCase (owed : Nat) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rav-mordekhai» = true ∧
     inPassage «avimi-of-hagronya» = true ∧
     inPassage «rava» = true ∧
     (words.drop 6).take 4 = ["ופש", "ליה", "חד", "זוזא"] ∧
     (words.drop 40).take 5 = ["זוזא", "כזוזי", "דמי", "ולא", "קני"]) ∧
    (owed = 1 → ¬ acquires owed) := by
  refine ⟨by decide, ?_⟩
  unfold acquires
  omega

theorem consequence (c : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rav-mordekhai» = true ∧
     inPassage «avimi-of-hagronya» = true ∧
     inPassage «rava» = true ∧
     (words.drop 54).take 5 = ["והא", "אמרינן", "משמיה", "דרבא", "קני"] ∧
     (words.drop 61).take 4 = ["תתרגם", "שמעתיך", "במוכר", "שדהו"]) ∧
    (reportApplies c = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.OneZuzOutstanding
