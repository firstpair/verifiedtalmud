import VerifiedTalmud.Catalog
/-! 44a:3, 44a:17. Use the two textual examples of day one and day ten. Compare the two age filters alone, without treating age as sufficient for either ritual classification. Compare paternal brothers with a direct path from the same father and a maternal estate for which they lack such a path. Assume other inheritance conditions are met. The child matters exactly when he inherits and passes on property otherwise unavailable. -/
namespace Talmud.InfancyAndTheRouteOfInheritance
open Catalog

def paragraph3 : List String := ["בת", "י'", "ימים", "לזיבה", "מנא", "ה\"מ", "דת\"ר", "אשה", "אין", "לי", "אלא", "אשה", "בת", "י'", "ימים", "לזיבה", "מנין", "ת\"ל", "ואשה"]
def paragraph17 : List String := ["נוחל", "ומנחיל", "נוחל", "ממאן", "מאביו", "ומנחיל", "למאן", "לאחיו", "מאביו", "אי", "בעי", "מאבוה", "לירתי", "ואי", "בעי", "מיניה", "לירתי"]
def context44ap18 : List String := ["אמר", "רב", "ששת", "נוחל", "בנכסי", "האם", "להנחיל", "לאחיו", "מן", "האב", "ודוקא", "בן", "יום", "אחד", "אבל", "עובר", "לא", "מ\"ט", "דהוא", "מיית", "ברישא", "ואין", "הבן", "יורש", "את", "אמו"]
def context44ap2 : List String := ["גמ׳", "מנהני", "מילי", "דת\"ר", "אשה", "אין", "לי", "אלא", "אשה", "בת", "יום", "אחד", "לנדה", "מנין", "ת\"ל", "ואשה"]
def words : List String := paragraph3 ++ paragraph17

def route (direct childInherits siblingsSucceed : Bool) :=
  direct || (childInherits && siblingsSucceed)

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((context44ap18.drop 0).take 3 = ["אמר", "רב", "ששת"]) else
  false

theorem ages (n : Nat) :
    ((context44ap2.drop 9).take 7 = ["בת", "יום", "אחד", "לנדה", "מנין", "ת\"ל", "ואשה"] ∧
     (words.drop 12).take 7 = ["בת", "י'", "ימים", "לזיבה", "מנין", "ת\"ל", "ואשה"]) ∧
    ((1 ≤ n ∧ ¬10 ≤ n) ↔ 0 < n ∧ n ≤ 9) := by
  refine ⟨by decide, ?_⟩
  omega

theorem estate (d c s : Bool) :
    (inPassage «rav-sheshet» = true ∧
     (context44ap18.drop 3).take 7 = ["נוחל", "בנכסי", "האם", "להנחיל", "לאחיו", "מן", "האב"] ∧
     (words.drop 21).take 7 = ["נוחל", "ממאן", "מאביו", "ומנחיל", "למאן", "לאחיו", "מאביו"]) ∧
    (route d c s ≠ d ↔ d = false ∧ c = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases c <;> cases s <;> decide

end Talmud.InfancyAndTheRouteOfInheritance
