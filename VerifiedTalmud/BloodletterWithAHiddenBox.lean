import VerifiedTalmud.Catalog
/-! 21b:15–16. First flag: the patient has money; second: he must pay in view. Abba kept a box in a hidden place, so nobody paid in view and a patient without money was never shamed. From a Torah scholar he took no fee, whatever his usual fee, and gave him coins besides; Abaye later sent two scholars to test him. -/
namespace Talmud.BloodletterWithAHiddenBox
open Catalog

def paragraph15 : List String := ["ומאי", "הוו", "עובדיה", "דאבא", "אומנא", "דכי", "הוה", "עביד", "מילתא", "הוה", "מחית", "גברי", "לחוד", "ונשי", "לחוד", "ואית", "ליה", "לבושא", "דאית", "ביה", "קרנא", "דהוות", "בזיעא", "כי", "כוסילתא", "כי", "הוות", "אתיא", "ליה", "איתתא", "הוה", "מלביש", "לה", "כי", "היכי", "דלא", "ניסתכל", "בה", "ואית", "ליה", "דוכתא", "דצניעא", "דשדי", "ביה", "פשיטי", "דשקיל", "דאית", "ליה", "שדי", "ביה", "דלית", "ליה", "לא", "מיכסיף"]
def paragraph16 : List String := ["כי", "הוה", "אתרמי", "ליה", "צורבא", "מרבנן", "אגרא", "מיניה", "לא", "שקיל", "ובתר", "דקאי", "יהיב", "ליה", "פשיטי", "ואמר", "ליה", "זיל", "בריא", "נפשך", "יומא", "חד", "שדר", "אביי", "זוגא", "דרבנן", "למיבדקיה", "אותבינהו", "ואכלינהו", "ואשקינהו", "ומך", "להו", "ביסתרקי", "בליליא"]

def words : List String := paragraph15 ++ paragraph16
abbrev shamed (hasMoney paysOpenly : Bool) : Bool := paysOpenly && !hasMoney
abbrev received (scholar : Bool) (fee : Nat) : Nat := if scholar then 0 else fee

def inPassage (p : Person) : Bool :=
  if p = «abba-the-bloodletter» then decide ((words.drop 3).take 2 = ["דאבא", "אומנא"]) else
  if p = «abaye» then decide ((words.drop 77).take 1 = ["אביי"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «abba-the-bloodletter» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 45).take 9 = ["דשקיל", "דאית", "ליה", "שדי", "ביה", "דלית", "ליה", "לא", "מיכסיף"]) ∧
    (shamed h false = false ∧ shamed false true = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (f : Nat) :
    (inPassage «abba-the-bloodletter» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 60).take 4 = ["אגרא", "מיניה", "לא", "שקיל"]) ∧
    (received true f = 0 ∧ received false f = f) := by
  refine ⟨by decide, ?_⟩
  simp [received]

end Talmud.BloodletterWithAHiddenBox
