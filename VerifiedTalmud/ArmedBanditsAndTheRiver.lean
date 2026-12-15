import VerifiedTalmud.Catalog
/-! 22a:2–3. The first flag marks that the owner sees the taking, the second that he can rescue the item. Rav Pappa reads “thief” as an armed bandit, whom the owner sees. The flags are as before. Where the owner can rescue his beams from the river he does not despair. -/
namespace Talmud.ArmedBanditsAndTheRiver
open Catalog

def paragraph2 : List String := ["בשלמא", "גזלן", "וירדן", "דקא", "חזי", "להו", "ומיאש", "אלא", "גנב", "מי", "קא", "חזי", "ליה", "דמיאש", "תרגמה", "רב", "פפא", "בלסטים", "מזוין", "אי", "הכי", "היינו", "גזלן", "תרי", "גווני", "גזלן"]
def paragraph3 : List String := ["ת\"ש", "שטף", "נהר", "קוריו", "עציו", "ואבניו", "ונתנו", "בתוך", "שדה", "חבירו", "הרי", "אלו", "שלו", "מפני", "שנתיאשו", "הבעלים", "טעמא", "דנתיאשו", "הבעלים", "הא", "סתמא", "לא", "הכא", "במאי", "עסקינן", "כשיכול", "להציל"]

def words : List String := paragraph2 ++ paragraph3
abbrev despairs (owner_sees canRescue : Bool) : Bool := owner_sees && !canRescue

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 14).take 3 = ["תרגמה", "רב", "פפא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 14).take 5 = ["תרגמה", "רב", "פפא", "בלסטים", "מזוין"]) ∧
    (despairs true false = true ∧ despairs false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 48).take 5 = ["הכא", "במאי", "עסקינן", "כשיכול", "להציל"]) ∧
    (despairs s true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ArmedBanditsAndTheRiver
