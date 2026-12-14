import VerifiedTalmud.Catalog
/-! 5b:17–20. The objection compares it to things from which no benefit is taken and to which the law of misuse does not apply. A baraita then says misuse does apply. A true flag marks a contribution that would weaken the hands of the builders, as in the verse from Ezra. -/
namespace Talmud.GentileValuationHidden
open Catalog

def paragraph17 : List String := ["ורבי", "יהודה", "האי", "לא", "לכם", "ולנו", "מאי", "עביד", "ליה", "אמר", "רב", "חסדא", "אמר", "אבימי", "וערכו", "נגנז"]
def paragraph18 : List String := ["אלא", "מעתה", "לא", "ימעלו", "בו", "דתנן", "חמש", "חטאות", "המתות", "ומעות", "ההולכות", "לים", "המלח", "לא", "נהנין", "ולא", "מועלין"]
def paragraph19 : List String := ["אלמה", "תניא", "גבי", "קדשי", "עובדי", "כוכבים", "במה", "דברים", "אמורים", "בקדשי", "מזבח", "אבל", "בקדשי", "בדק", "הבית", "מועלין", "בהן"]
def paragraph20 : List String := ["אלא", "אמר", "רבא", "משום", "רפיון", "ידים", "הוא", "דכתיב", "(עזרא", "ד,", "ד)", "ויהי", "עם", "הארץ", "מרפין", "ידי", "עם", "יהודה", "ומבהלים", "אותם", "לבנות:"]

def words : List String := paragraph17 ++ paragraph18 ++ paragraph19 ++ paragraph20
abbrev misuse (hidden : Bool) := !hidden
abbrev refused (weakensHands : Bool) := weakensHands

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 11).take 1 = ["חסדא"]) else
  if p = «avimi» then decide ((words.drop 13).take 1 = ["אבימי"]) else
  if p = «rava» then decide ((words.drop 51).take 3 = ["אמר", "רבא", "משום"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «avimi» = true ∧
     inPassage «rava» = true ∧
     (words.drop 14).take 2 = ["וערכו", "נגנז"] ∧
     (words.drop 29).take 4 = ["לא", "נהנין", "ולא", "מועלין"]) ∧
    (misuse h = true ↔ h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (w : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «avimi» = true ∧
     inPassage «rava» = true ∧
     (words.drop 53).take 4 = ["משום", "רפיון", "ידים", "הוא"]) ∧
    (refused w = true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.GentileValuationHidden
