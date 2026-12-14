import VerifiedTalmud.Catalog
/-! 7b:1–3. The first flag says the gift serves as Purim portions, the second that it relieves a poor recipient. A substantial gift to a poor scholar counts for both. Sender 0 is Rabba, who sent dates and roasted flour; sender 1 is the recipient, who sent ginger and long peppers. Rabba is Rabba bar Naḥmani, Abaye’s uncle; the recipient Marei bar Mar (מרי בר מר) is not in the catalog and is left unnamed. -/
namespace Talmud.SweetForPungentPurimPortions
open Catalog

def paragraph1 : List String := ["קיימת", "בנו", "רבינו", "ומשלוח", "מנות", "איש", "לרעהו", "ומתנות", "לאביונים"]
def paragraph2 : List String := ["רבה", "שדר", "ליה", "למרי", "בר", "מר", "ביד", "אביי", "מלא", "טסקא", "דקשבא", "ומלי", "כסא", "קמחא", "דאבשונא", "אמר", "ליה", "אביי", "השתא", "אמר", "מרי", "אי", "חקלאה", "מלכא", "ליהוי", "דיקולא", "מצואריה", "לא", "נחית"]
def paragraph3 : List String := ["הדר", "שדר", "ליה", "איהו", "מלא", "טסקא", "דזנגבילא", "ומלא", "כסא", "דפלפלתא", "אריכא", "אמר", "אביי", "השתא", "אמר", "מר", "אנא", "שדרי", "ליה", "חוליא", "ואיהו", "שדר", "לי", "חורפא"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev mitzvot (portions gifts : Bool) : Nat := (if portions then 1 else 0) + (if gifts then 1 else 0)
abbrev sweet (sender : Nat) : Bool := sender = 0

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 9).take 3 = ["רבה", "שדר", "ליה"]) else
  if p = «abaye» then decide ((words.drop 15).take 2 = ["ביד", "אביי"]) else
  false

theorem textualCase  :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 3).take 6 = ["ומשלוח", "מנות", "איש", "לרעהו", "ומתנות", "לאביונים"]) ∧
    (mitzvot true true = 2 ∧ mitzvot true false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 54).take 8 = ["אנא", "שדרי", "ליה", "חוליא", "ואיהו", "שדר", "לי", "חורפא"]) ∧
    (sweet 0 = true ∧ sweet 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SweetForPungentPurimPortions
