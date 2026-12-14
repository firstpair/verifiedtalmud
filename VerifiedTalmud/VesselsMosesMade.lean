import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 16b:4–7. The flags mark a vessel Moses made, anointing, and use in the service. Moses’ vessels were consecrated by anointing; later vessels by their service, so later generations do not do exactly as then. The verse ties them to service: a later vessel used in the service is consecrated, an anointed one that was not used is not. -/
namespace Talmud.VesselsMosesMade
open Catalog

def paragraph4 : List String := ["ואין", "מוסיפין", "על", "העיר:", "מנהני", "מילי", "אמר", "רב", "שימי", "בר", "חייא", "אמר", "קרא", "(שמות", "כה,", "ט)", "ככל", "אשר", "אני", "מראה", "אותך", "את", "תבנית", "המשכן", "וכן", "תעשו", "לדורות", "הבאין"]
def paragraph5 : List String := ["מתיב", "רבא", "כל", "הכלים", "שעשה", "משה", "משיחתן", "מקדשן", "מיכן", "ואילך", "עבודתן", "מחנכתן", "ואמאי", "נימא", "וכן", "תעשו", "לדורות", "הבאין"]
def paragraph6 : List String := ["שאני", "התם", "דאמר", "קרא", "(במדבר", "ז,", "א)", "וימשחם", "ויקדש", "אותם", "אותם", "במשיחה", "ולא", "לדורות", "במשיחה"]
def paragraph7 : List String := ["ואימא", "אותם", "במשיחה", "ולדורות", "אי", "במשיחה", "אי", "בעבודה", "אמר", "רב", "פפא", "אמר", "קרא", "(במדבר", "ד,", "יב)", "אשר", "ישרתו", "בם", "בקודש", "הכתוב", "תלאן", "בשירות"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7
abbrev consecrated (mosesVessel anointed used : Bool) : Bool := if mosesVessel then anointed else used

def inPassage (p : Person) : Bool :=
  if p = «rav-shimi-b-hiyya» then decide ((words.drop 6).take 5 = ["אמר", "רב", "שימי", "בר", "חייא"]) else
  if p = «rava» then decide ((words.drop 28).take 3 = ["מתיב", "רבא", "כל"]) else
  if p = «moses» then decide ((words.drop 31).take 3 = ["הכלים", "שעשה", "משה"]) else
  if p = «rav-pappa» then decide ((words.drop 69).take 4 = ["אמר", "רב", "פפא", "אמר"]) else
  false

theorem textualCase (a u : Bool) :
    (inPassage «rav-shimi-b-hiyya» = true ∧
     inPassage «rava» = true ∧
     inPassage «moses» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 34).take 6 = ["משיחתן", "מקדשן", "מיכן", "ואילך", "עבודתן", "מחנכתן"]) ∧
    (consecrated true a u = a ∧ consecrated false a u = u) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases u <;> decide

theorem consequence  :
    (inPassage «rav-shimi-b-hiyya» = true ∧
     inPassage «rava» = true ∧
     inPassage «moses» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 81).take 3 = ["הכתוב", "תלאן", "בשירות"]) ∧
    (consecrated false false true = true ∧ consecrated false true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.VesselsMosesMade
