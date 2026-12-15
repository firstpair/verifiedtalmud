import VerifiedTalmud.Catalog
/-! 7b:1–2. Represent two sons as attending or staying behind. Any split assigns different public roles even when the chosen son changes. Consider a person otherwise bound to appear. The cited interpretation tests ability to ascend with everyone else. -/
namespace Talmud.AscendingTogetherAndTheThreeOccupations
open Catalog

def paragraph1 : List String := ["א\"ל", "אביי", "פשיטא", "הי", "מינייהו", "משוית", "להו", "פושעים", "והי", "מינייהו", "משוית", "להו", "זריזין"]
def paragraph2 : List String := ["אלא", "קרא", "למאי", "אתא", "לכדאחרים", "דתניא", "אחרים", "אומרים", "המקמץ", "והמצרף", "נחשת", "והבורסי", "פטורין", "מן", "הראייה", "שנאמר", "(דברים", "טז,", "טז)", "כל", "זכורך", "מי", "שיכול", "לעלות", "עם", "כל", "זכורך", "יצאו", "אלו", "שאין", "יכולין", "לעלות", "עם", "כל", "זכורך:"]

def words : List String := paragraph1 ++ paragraph2
abbrev unequal (first second : Bool) := first != second
abbrev exempt (otherwiseBound canJoin : Bool) := otherwiseBound && !canJoin

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 0).take 13 = ["א\"ל", "אביי", "פשיטא", "הי", "מינייהו", "משוית", "להו", "פושעים", "והי", "מינייהו", "משוית", "להו", "זריזין"]) ∧
    (unequal a (!a) = true ∧ unequal (!a) a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (c : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 21).take 7 = ["המקמץ", "והמצרף", "נחשת", "והבורסי", "פטורין", "מן", "הראייה"] ∧
     (words.drop 40).take 8 = ["יצאו", "אלו", "שאין", "יכולין", "לעלות", "עם", "כל", "זכורך:"]) ∧
    (exempt true c = true ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.AscendingTogetherAndTheThreeOccupations
