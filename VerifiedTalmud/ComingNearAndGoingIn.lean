import VerifiedTalmud.Catalog
/-! 19b:18–20. The third flag selects Rabbi’s view. Rabbi reads “when they come near”, Rabbi Elazar son of Rabbi Shimon “when they go in”. One would have required washing at each approach; “when they go in” is written to prevent that. -/
namespace Talmud.ComingNearAndGoingIn
open Catalog

def paragraph18 : List String := ["וצריכא", "דאי", "אשמעינן", "קמייתא", "בההיא", "קאמר", "רבי", "דפסק", "ליה", "מעבודה", "לעבודה", "אבל", "בהא", "דלא", "פסק", "ליה", "אימא", "מודי", "ליה", "רבי", "לרבי", "אלעזר", "ברבי", "שמעון", "ואי", "אשמעינן", "בהא", "בהא", "קאמר", "רבי", "אלעזר", "ברבי", "שמעון", "אבל", "בהא", "אימא", "מודי", "ליה", "לרבי", "צריכא"]
def paragraph19 : List String := ["מאי", "טעמא", "דרבי", "דכתיב", "(שמות", "ל,", "כ)", "בגשתם", "מ\"ט", "דרבי", "אלעזר", "בר\"ש", "דכתיב", "(שמות", "ל,", "כ)", "בבואם"]
def paragraph20 : List String := ["ואידך", "נמי", "הא", "כתיב", "בבואם", "אי", "כתיב", "בגשתם", "ולא", "כתיב", "בבואם", "הוה", "אמינא", "על", "כל", "גישה", "וגישה", "כתב", "רחמנא", "בבואם"]

def words : List String := paragraph18 ++ paragraph19 ++ paragraph20
abbrev washAgain (wentIn cameNear rabbisView : Bool) := if rabbisView then cameNear else wentIn
abbrev everyApproach (onlyComeNearWritten : Bool) (goInWritten : Bool) := onlyComeNearWritten && !goInWritten

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 5).take 3 = ["קאמר", "רבי", "דפסק"]) else
  if p = «rabbi-elazar-b-shimon» then decide ((words.drop 20).take 4 = ["לרבי", "אלעזר", "ברבי", "שמעון"]) else
  false

theorem textualCase (e a : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 40).take 4 = ["מאי", "טעמא", "דרבי", "דכתיב"]) ∧
    (washAgain e a true = a ∧ washAgain e a false = e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases a <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 68).take 6 = ["הוה", "אמינא", "על", "כל", "גישה", "וגישה"]) ∧
    (everyApproach true c = true ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.ComingNearAndGoingIn
