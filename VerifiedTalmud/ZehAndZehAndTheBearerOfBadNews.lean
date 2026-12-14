import VerifiedTalmud.Catalog
/-! 15a:12–13. The verse says “zeh” twice; Rabbi Yitzḥak links the pair to the tablets written “on this side and on that” (מזה ומזה), asking whether Israel had transgressed the five books of the Torah. The first flag marks bad news, the second the messenger who carried the question. One does not bring back bad news in person. -/
namespace Talmud.ZehAndZehAndTheBearerOfBadNews
open Catalog

def paragraph12 : List String := ["לדעת", "מה", "זה", "ועל", "מה", "זה", "אמר", "רבי", "יצחק", "שלחה", "לו", "שמא", "עברו", "ישראל", "על", "חמשה", "חומשי", "תורה", "דכתיב", "בהן", "(שמות", "לב,", "טו)", "מזה", "ומזה", "הם", "כתובים"]
def paragraph13 : List String := ["ויגידו", "למרדכי", "את", "דברי", "אסתר", "ואילו", "איהו", "לא", "אזל", "לגביה", "מכאן", "שאין", "משיבין", "על", "הקלקלה"]

def words : List String := paragraph12 ++ paragraph13
abbrev zehCount (first second : Bool) : Nat := (if first then 1 else 0) + (if second then 1 else 0)
abbrev deliversInPerson (badNews messenger : Bool) : Bool := messenger && !badNews

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 7).take 3 = ["רבי", "יצחק", "שלחה"]) else
  if p = «mordekhai» then decide ((words.drop 28).take 1 = ["למרדכי"]) else
  if p = «esther» then decide ((words.drop 31).take 1 = ["אסתר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yitzhak» = true ∧
     inPassage «mordekhai» = true ∧
     inPassage «esther» = true ∧
     (words.drop 11).take 7 = ["שמא", "עברו", "ישראל", "על", "חמשה", "חומשי", "תורה"]) ∧
    (zehCount true true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     inPassage «mordekhai» = true ∧
     inPassage «esther» = true ∧
     (words.drop 37).take 5 = ["מכאן", "שאין", "משיבין", "על", "הקלקלה"]) ∧
    (deliversInPerson b true = true ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.ZehAndZehAndTheBearerOfBadNews
