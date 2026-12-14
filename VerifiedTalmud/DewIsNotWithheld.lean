import VerifiedTalmud.Catalog
/-! 3a:13–14. Kind 0 is rain, 1 dew, 2 wind; the flag marks one who wishes to mention them. Dew and wind are never withheld, so they are optional. Elijah swore by two, dew and rain; God promised Elijah only the rain, so the dew had not been held back. -/
namespace Talmud.DewIsNotWithheld
open Catalog

def paragraph13 : List String := ["תנא", "בטל", "וברוחות", "לא", "חייבו", "חכמים", "להזכיר", "ואם", "בא", "להזכיר", "מזכיר", "מ\"ט", "א\"ר", "חנינא", "לפי", "שאין", "נעצרין"]
def paragraph14 : List String := ["וטל", "מנלן", "דלא", "מיעצר", "דכתיב", "(מלכים", "א", "יז,", "יג)", "ויאמר", "אליהו", "התשבי", "מתושבי", "גלעד", "אל", "אחאב", "חי", "ה'", "אלהי", "ישראל", "אשר", "עמדתי", "לפניו", "אם", "יהיה", "השנים", "האלה", "טל", "ומטר", "כי", "אם", "לפי", "דברי", "וכתיב", "(מלכים", "א", "יח,", "א)", "לך", "הראה", "אל", "אחאב", "ואתנה", "מטר", "על", "פני", "האדמה", "ואילו", "טל", "לא", "קאמר", "ליה", "מאי", "טעמא", "משום"]

def words : List String := paragraph13 ++ paragraph14
abbrev withheld (kind : Nat) : Bool := kind == 0
abbrev mustMention (kind : Nat) (wants : Bool) : Bool := withheld kind
abbrev mayMention (kind : Nat) (wants : Bool) : Bool := withheld kind || wants
abbrev unrestored (swore promised : Nat) : Nat := swore - promised

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 13).take 4 = ["חנינא", "לפי", "שאין", "נעצרין"]) else
  if p = «elijah» then decide ((words.drop 26).take 3 = ["ויאמר", "אליהו", "התשבי"]) else
  if p = «ahab» then decide ((words.drop 31).take 3 = ["אל", "אחאב", "חי"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «elijah» = true ∧
     inPassage «ahab» = true ∧
     (words.drop 3).take 4 = ["לא", "חייבו", "חכמים", "להזכיר"]) ∧
    (mustMention 1 w = false ∧ mustMention 2 w = false ∧ mayMention 1 w = w ∧ mustMention 0 w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (s p : Nat) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «elijah» = true ∧
     inPassage «ahab» = true ∧
     (words.drop 64).take 5 = ["ואילו", "טל", "לא", "קאמר", "ליה"]) ∧
    (s = 2 → p = 1 → unrestored s p = 1) := by
  refine ⟨by decide, ?_⟩
  unfold unrestored
  omega

end Talmud.DewIsNotWithheld
