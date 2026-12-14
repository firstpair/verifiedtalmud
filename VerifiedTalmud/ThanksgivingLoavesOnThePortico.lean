import VerifiedTalmud.Catalog
/-! 13b:13–15. The first flag says the animal was slaughtered over the loaves, the second that its blood counts as sprinkled. The blood was received in a cup and then spilled; Rabbi Elazar son of Rabbi Shimon holds with his father that blood about to be sprinkled counts as sprinkled. Signal 0 means all eat leaven, 1 that they neither eat nor burn, 2 that all burn. While both loaves lay there all ate; when one was removed they suspended; when both were removed all burned. The Rabbi Elazar of the baraita is left unnamed. -/
namespace Talmud.ThanksgivingLoavesOnThePortico
open Catalog

def paragraph13 : List String := ["אפי'", "תימא", "ר'", "אלעזר", "ברבי", "שמעון", "הכא", "במאי", "עסקינן", "כגון", "שנתקבל", "הדם", "בכוס", "ונשפך"]
def paragraph14 : List String := ["ור\"א", "בר\"ש", "סבר", "ליה", "כאבוה", "דאמר", "כל", "העומד", "לזרוק", "כזרוק", "דמי"]
def paragraph15 : List String := ["תנא", "משום", "רבי", "אלעזר", "אמרו", "כשירות", "היו", "כל", "זמן", "שמונחות", "כל", "העם", "אוכלין", "ניטלה", "אחת", "מהן", "תולין", "לא", "אוכלין", "ולא", "שורפין", "ניטלו", "שתיהן", "התחילו", "כולן", "שורפין"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15
abbrev loavesSanctified (slaughtered bloodTreatedAsSprinkled : Bool) : Bool := slaughtered && bloodTreatedAsSprinkled
abbrev signal (loavesLeft : Nat) : Nat := if loavesLeft = 2 then 0 else if loavesLeft = 1 then 1 else 2

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-shimon» then decide ((words.drop 3).take 3 = ["אלעזר", "ברבי", "שמעון"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 9).take 5 = ["כגון", "שנתקבל", "הדם", "בכוס", "ונשפך"]) ∧
    (loavesSanctified true true = true ∧ loavesSanctified false b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence  :
    (inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 38).take 8 = ["ניטלה", "אחת", "מהן", "תולין", "לא", "אוכלין", "ולא", "שורפין"]) ∧
    (signal 2 = 0 ∧ signal 1 = 1 ∧ signal 0 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThanksgivingLoavesOnThePortico
