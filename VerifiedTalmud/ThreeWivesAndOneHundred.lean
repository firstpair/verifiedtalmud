import VerifiedTalmud.Catalog
/-! 93a:2–3. The first flag marks a sale with a guarantee, the second that the field has actually been seized. The seller may say: show me the seizure and I will pay you. The inputs are the estate in dinars and the number of wives. With one hundred and ketubbot of one, two and three hundred, they divide equally, a third each (33 whole dinars, with the remainder shared). -/
namespace Talmud.ThreeWivesAndOneHundred
open Catalog

def paragraph2 : List String := ["איכא", "דאמרי", "אפי'", "באחריות", "נמי", "דאמר", "ליה", "אחוי", "טירפך", "ואשלם", "לך:"]
def paragraph3 : List String := ["מתני׳", "מי", "שהיה", "נשוי", "שלש", "נשים", "ומת", "כתובתה", "של", "זו", "מנה", "ושל", "זו", "מאתים", "ושל", "זו", "שלש", "מאות", "ואין", "שם", "אלא", "מנה", "חולקין", "בשוה"]

def words : List String := paragraph2 ++ paragraph3
abbrev mustRefund (withGuarantee seized : Bool) : Bool := withGuarantee && seized
abbrev eachGets (estate wives : Nat) : Nat := estate / wives

theorem textualCase (g : Bool) :
    ((words.drop 7).take 3 = ["אחוי", "טירפך", "ואשלם"]) ∧
    (mustRefund g false = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence  :
    ((words.drop 29).take 6 = ["ואין", "שם", "אלא", "מנה", "חולקין", "בשוה"]) ∧
    (eachGets 100 3 = 33 ∧ eachGets 300 3 = 100) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeWivesAndOneHundred
