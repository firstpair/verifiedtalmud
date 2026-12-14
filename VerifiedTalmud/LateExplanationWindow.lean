import VerifiedTalmud.Catalog
/-! 89a:12. Measure the delay of the explanation in days and read the ten days inclusively. Model the view that excludes his opinion as a limit of zero days. -/
namespace Talmud.LateExplanationWindow
open Catalog

def words : List String := ["לא", "אמרו", "והא", "לא", "אמרו", "ולא", "כלום", "לאפוקי", "מדרבה", "בר", "רב", "הונא", "דאמר", "אמתלא", "שאמרו", "אפי'", "מכאן", "ועד", "י'", "ימים", "קמ\"ל", "לא", "אמרו", "הוא", "דהויא", "אמתלא", "הא", "אמרו", "לא", "הויא", "אמתלא"]

def accepted (delay limit : Nat) := delay ≤ limit

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-rav-huna» then decide ((words.drop 8).take 4 = ["מדרבה", "בר", "רב", "הונא"]) else
  false

theorem textualCase (d : Nat) :
    (inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 13).take 7 = ["אמתלא", "שאמרו", "אפי'", "מכאן", "ועד", "י'", "ימים"]) ∧
    (accepted d 10 ↔ d ≤ 10) := by
  refine ⟨by decide, ?_⟩
  unfold accepted
  omega

theorem consequence (d : Nat) :
    (inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 7).take 5 = ["לאפוקי", "מדרבה", "בר", "רב", "הונא"]) ∧
    ((accepted d 10 ∧ ¬ accepted d 0) ↔ 0 < d ∧ d ≤ 10) := by
  refine ⟨by decide, ?_⟩
  unfold accepted
  omega

end Talmud.LateExplanationWindow
