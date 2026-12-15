import VerifiedTalmud.Catalog
/-! 48a:18–21. Model only the possibility that the upper sign precedes the lower. Prior means the lower sign had already appeared, whether still observable or not. Use the first answer to the second citation, leaving its alternative interpretation separate. -/
namespace Talmud.TextualOrderAndTheInferenceFromTheLaterSign
open Catalog

def paragraph18 : List String := ["קמ\"ל", "דאי", "אפשר", "ודאי", "אתי", "ומנתר", "הוא", "דנתר"]
def paragraph19 : List String := ["בשלמא", "לר\"מ", "היינו", "דכתיב", "(יחזקאל", "טז,", "ז)", "שדים", "נכונו", "ושערך", "צמח", "אלא", "לרבנן", "איפכא", "מבעי", "ליה", "ה\"ק", "כיון", "ששדים", "נכונו", "בידוע", "ששערך", "צמח"]
def paragraph20 : List String := ["בשלמא", "לר\"מ", "היינו", "דכתיב", "(יחזקאל", "כג,", "כא)", "בעשות", "ממצרים", "דדיך", "למען", "שדי", "נעוריך", "אלא", "לרבנן", "איפכא", "מבעי", "ליה"]
def paragraph21 : List String := ["ה\"ק", "כיון", "שבאו", "דדיך", "בידוע", "שבאו", "נעוריך", "ואיבעית", "אימא", "מאי", "שדי", "כולה", "בדדי", "כתיב", "וה\"ק", "הקב\"ה", "לישראל"]

def words : List String := paragraph18 ++ paragraph19 ++ paragraph20 ++ paragraph21
abbrev attribution := («rabbi-meir»,«ezekiel»)
abbrev consistent (meir upper priorLower : Bool) := meir || !upper || priorLower

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 9).take 1 = ["לר\"מ"]) else
  if p = «ezekiel» then decide ((words.drop 12).take 1 = ["(יחזקאל"]) else
  false

theorem textualCase (u p : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «ezekiel» = true ∧
     (words.drop 0).take 8 = ["קמ\"ל", "דאי", "אפשר", "ודאי", "אתי", "ומנתר", "הוא", "דנתר"] ∧
     (words.drop 8).take 7 = ["בשלמא", "לר\"מ", "היינו", "דכתיב", "(יחזקאל", "טז,", "ז)"]) ∧
    (attribution = («rabbi-meir»,«ezekiel») ∧ (consistent true u p ≠ consistent false u p ↔ u = true ∧ p = false)) := by
  refine ⟨by decide, ?_⟩
  cases u <;> cases p <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «ezekiel» = true ∧
     (words.drop 25).take 6 = ["כיון", "ששדים", "נכונו", "בידוע", "ששערך", "צמח"] ∧
     (words.drop 50).take 6 = ["כיון", "שבאו", "דדיך", "בידוע", "שבאו", "נעוריך"]) ∧
    (consistent false true p = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.TextualOrderAndTheInferenceFromTheLaterSign
