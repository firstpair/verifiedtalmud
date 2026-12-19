import VerifiedTalmud.Catalog
/-! 58a:12–14. Rabbi Bena’a explains his wife’s words by a waterskin. Assume the animal supplies meat and skin. The last clue requires that the hide now hold water. The answer motivates his appointment. The gate rule initially disqualifies any judge summoned. The revision on 58b:1 requires an adverse monetary judgment as well, defeating arbitrary disqualification by summons alone. -/
namespace Talmud.BenaasRiddleAndTheGateRule
open Catalog

def paragraph12 : List String := ["אזלא", "דביתהו", "אמרה", "להו", "עבדא", "חד", "הוה", "לי", "פסקו", "לרישיה", "ופשטו", "למשכיה", "ואכלו", "בישריה", "וקא", "מלו", "ביה", "מיא", "ומשקו", "ביה", "לחברייא", "ולא", "קא", "יהבי", "לי", "דמי", "ולא", "אגריה"]
def paragraph13 : List String := ["לא", "ידעי", "מאי", "קא", "אמרה", "להו", "אמרי", "ניתו", "לחכימא", "דיהודאי", "ולימא", "קריוהו", "לר'", "בנאה", "אמר", "להו", "זרנוקא", "אמרה", "לכו", "אמרי", "הואיל", "וחכים", "כולי", "האי", "ליתיב", "אבבא", "ונידון", "דינא"]
def paragraph14 : List String := ["חזא", "דהוה", "כתיב", "באבולא", "כל", "דיין", "דמתקרי", "לדין", "לא", "שמיה", "דיין", "אמר", "להו", "אלא", "מעתה", "אתא", "איניש", "מעלמא"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
def context58bp1 : List String := ["ומזמין", "(להו)", "לדינא", "פסליה", "אלא", "כל", "דיין", "דמתקרי", "לדין", "ומפקין", "מיניה", "ממונא", "בדין", "לאו", "שמיה", "דיין", "כתבו", "הכי", "ברם", "סאבי", "דיהודאי", "אמרי", "כל", "דיין", "דמתקרי", "לדין", "ומפקין", "מיניה", "ממונא", "בדין", "לאו", "שמיה", "דיין"]
def fits (edible skin water : Bool) := edible && skin && water
def barred (revised summoned loses : Bool) := summoned && (!revised || loses)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-bannaah» then decide ((words.drop 40).take 2 = ["לר'", "בנאה"]) else
  false

theorem textualCase (holds : Bool) :
    (inPassage «rabbi-bannaah» = true ∧
     (words.drop 8).take 6 = ["פסקו", "לרישיה", "ופשטו", "למשכיה", "ואכלו", "בישריה"] ∧
     (words.drop 14).take 4 = ["וקא", "מלו", "ביה", "מיא"] ∧
     (words.drop 44).take 3 = ["זרנוקא", "אמרה", "לכו"] ∧
     (words.drop 52).take 4 = ["ליתיב", "אבבא", "ונידון", "דינא"]) ∧
    ((context58bp1.drop 5).take 11 = ["כל", "דיין", "דמתקרי", "לדין", "ומפקין", "מיניה", "ממונא", "בדין", "לאו", "שמיה", "דיין"] ∧ (fits true true holds = true ↔ holds = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases holds <;> decide

theorem consequence (called loses : Bool) :
    (inPassage «rabbi-bannaah» = true ∧
     (words.drop 60).take 7 = ["כל", "דיין", "דמתקרי", "לדין", "לא", "שמיה", "דיין"] ∧
     (words.drop 69).take 5 = ["אלא", "מעתה", "אתא", "איניש", "מעלמא"]) ∧
    ((context58bp1.drop 5).take 11 = ["כל", "דיין", "דמתקרי", "לדין", "ומפקין", "מיניה", "ממונא", "בדין", "לאו", "שמיה", "דיין"] ∧ (barred false called loses ≠ barred true called loses ↔ called = true ∧ loses = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases called <;> cases loses <;> decide

end Talmud.BenaasRiddleAndTheGateRule
