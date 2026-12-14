import VerifiedTalmud.Catalog
/-! 105a:1–2. First flag: the claim is a lien on land; second: the one who swore knew of the debt. No fifth is paid for denying a lien on land. The father’s sack with the stolen item was deposited with others: the item is there, so the principal is paid; he did not know, and swore truly, so no fifth is paid. -/
namespace Talmud.NoFifthForDenyingALienOnLand
open Catalog

def paragraph1 : List String := ["בשעמד", "בדין", "אי", "בשעמד", "בדין", "אפילו", "חומש", "נמי", "משלם", "אמר", "רב", "הונא", "בריה", "דרב", "יהושע", "לפי", "שאין", "משלמין", "חומש", "על", "כפירת", "שעבוד", "קרקעות"]
def paragraph2 : List String := ["רבא", "אמר", "הכא", "במאי", "עסקינן", "כגון", "שהיתה", "דיסקייא", "של", "אביו", "מופקדת", "ביד", "אחרים", "קרן", "משלם", "דהא", "איתיה", "חומש", "לא", "משלם", "דכי", "אישתבע", "בקושטא", "אישתבע", "דהא", "לא", "הוה", "ידע:"]

def words : List String := paragraph1 ++ paragraph2
abbrev fifthDue (land knew : Bool) : Bool := !land && knew
abbrev principalDue (extant : Bool) : Bool := extant

def inPassage (p : Person) : Bool :=
  if p = «rav-huna-b-r-yehoshua» then decide ((words.drop 9).take 6 = ["אמר", "רב", "הונא", "בריה", "דרב", "יהושע"]) else
  if p = «rava» then decide ((words.drop 23).take 1 = ["רבא"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «rav-huna-b-r-yehoshua» = true ∧
     inPassage «rava» = true ∧
     (words.drop 15).take 8 = ["לפי", "שאין", "משלמין", "חומש", "על", "כפירת", "שעבוד", "קרקעות"]) ∧
    (fifthDue true k = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (l : Bool) :
    (inPassage «rav-huna-b-r-yehoshua» = true ∧
     inPassage «rava» = true ∧
     (words.drop 28).take 8 = ["כגון", "שהיתה", "דיסקייא", "של", "אביו", "מופקדת", "ביד", "אחרים"]) ∧
    (principalDue true = true ∧ fifthDue l false = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.NoFifthForDenyingALienOnLand
