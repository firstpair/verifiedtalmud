import VerifiedTalmud.Catalog
/-! 105a:12–14. Rav Pappa’s dilemma separates the number of offerings from the number of kinds. In the stated two-offering branch every represented kind needs a witness. Count the two possible positive kind counts. Both a single offering and two of distinct kinds fit the proposed contrast. The counterexample accounts for the rejection of the inference. -/
namespace Talmud.OneKindOrSeveralOfferings
open Catalog

def paragraph12 : List String := ["אימא", "סיפא", "מנחות", "מין", "מנחות", "יביא", "שתים", "הא", "מיני", "מנחה", "חדא", "אלא", "מהא", "ליכא", "למשמע", "מינה:"]
def paragraph13 : List String := ["תא", "שמע", "מין", "מנחות", "עלי", "יביא", "שתי", "מנחות", "ממין", "אחד", "הא", "ממיני", "מנחה", "חדא"]
def paragraph14 : List String := ["דלמא", "הא", "מיני", "מנחה", "מביא", "שתי", "מנחות", "משני", "מינין"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
def context105ap8 : List String := ["מנחה", "מין", "המנחה", "[וכו']:", "בעי", "רב", "פפא", "מיני", "מנחה", "מהו"]
def context105ap10 : List String := ["או", "דלמא", "כיון", "דאמר", "מנחה", "חדא", "מנחה", "קאמר", "ומאי", "מיני", "מנחה", "הכי", "קאמר", "ממיני", "מנחה", "חדא", "מנחה", "עלי"]
def offerings (number kinds : Nat) := 1 ≤ kinds ∧ kinds ≤ number
def oneKindPair (number kinds : Nat) := number = 2 ∧ kinds = 1
def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((context105ap8.drop 5).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase (k : Nat) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 3).take 4 = ["מין", "מנחות", "יביא", "שתים"] ∧
     (words.drop 11).take 5 = ["אלא", "מהא", "ליכא", "למשמע", "מינה:"]) ∧
    (((context105ap8.drop 7).take 3 = ["מיני", "מנחה", "מהו"] ∧ (context105ap10.drop 5).take 3 = ["חדא", "מנחה", "קאמר"]) ∧ (offerings 2 k ↔ k = 1 ∨ k = 2)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold offerings
  omega

theorem consequence  :
    (inPassage «rav-pappa» = true ∧
     (words.drop 22).take 4 = ["שתי", "מנחות", "ממין", "אחד"] ∧
     (words.drop 35).take 4 = ["שתי", "מנחות", "משני", "מינין"]) ∧
    (((context105ap8.drop 7).take 3 = ["מיני", "מנחה", "מהו"]) ∧ (offerings 1 1 ∧ ¬ oneKindPair 1 1 ∧ offerings 2 2 ∧ ¬ oneKindPair 2 2)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold offerings oneKindPair
  omega

end Talmud.OneKindOrSeveralOfferings
