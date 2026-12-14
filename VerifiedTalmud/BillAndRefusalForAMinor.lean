import VerifiedTalmud.Catalog
/-! 44b:6–8. The flags say a bill of divorce and refusal are both required. Karna treats requiring both together as inconsistent. The flags say it is possible the father consented and possible he did not. Because both are possible, both procedures are required; if he surely did not consent, the bill is not needed. -/
namespace Talmud.BillAndRefusalForAMinor
open Catalog

def paragraph6 : List String := ["איתמר", "קטנה", "שנתקדשה", "שלא", "לדעת", "אביה", "אמר", "שמואל", "צריכה", "גט", "וצריכה", "מיאון", "אמר", "קרנא", "דברים", "בגו", "אם", "גט", "למה", "מיאון", "אם", "מיאון", "למה", "גט"]
def paragraph7 : List String := ["אמרו", "ליה", "הא", "מר", "עוקבא", "ובי", "דיניה", "בכפרי", "אפכוה", "שדרוה", "לקמיה", "דרב", "אמר", "להו", "האלהים", "צריכה", "גט", "וצריכה", "מיאון", "וחס", "ליה", "לזרעיה", "דאבא", "בר", "אבא", "דנימא", "הכי"]
def paragraph8 : List String := ["וטעמא", "מאי", "אמר", "רב", "אחא", "בריה", "דרב", "איקא", "צריכה", "גט", "שמא", "נתרצה", "האב", "בקידושין", "צריכה", "מיאון", "שמא", "לא", "נתרצה", "האב", "בקידושין", "ויאמרו", "אין", "קידושין", "תופסין", "באחותה"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev consistent (bill refusal : Bool) : Bool := !(bill && refusal)
abbrev bothRequired (maybeConsented maybeNotConsented : Bool) : Bool := maybeConsented && maybeNotConsented

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 6).take 3 = ["אמר", "שמואל", "צריכה"]) else
  if p = «karna» then decide ((words.drop 12).take 2 = ["אמר", "קרנא"]) else
  if p = «mar-ukva» then decide ((words.drop 26).take 3 = ["הא", "מר", "עוקבא"]) else
  if p = «rav» then decide ((words.drop 34).take 2 = ["לקמיה", "דרב"]) else
  if p = «avuha-di-shmuel» then decide ((words.drop 46).take 3 = ["דאבא", "בר", "אבא"]) else
  if p = «rav-aha-b-rav-iqa» then decide ((words.drop 53).take 6 = ["אמר", "רב", "אחא", "בריה", "דרב", "איקא"]) else
  false

theorem textualCase (b r : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «karna» = true ∧
     inPassage «mar-ukva» = true ∧
     inPassage «rav» = true ∧
     inPassage «avuha-di-shmuel» = true ∧
     inPassage «rav-aha-b-rav-iqa» = true ∧
     (words.drop 16).take 8 = ["אם", "גט", "למה", "מיאון", "אם", "מיאון", "למה", "גט"]) ∧
    (consistent b r = true ↔ ¬(b = true ∧ r = true)) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases r <;> decide

theorem consequence (c : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «karna» = true ∧
     inPassage «mar-ukva» = true ∧
     inPassage «rav» = true ∧
     inPassage «avuha-di-shmuel» = true ∧
     inPassage «rav-aha-b-rav-iqa» = true ∧
     (words.drop 59).take 12 = ["צריכה", "גט", "שמא", "נתרצה", "האב", "בקידושין", "צריכה", "מיאון", "שמא", "לא", "נתרצה", "האב"]) ∧
    (bothRequired true true = true ∧ bothRequired c false = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.BillAndRefusalForAMinor
