import VerifiedTalmud.Catalog
/-! 105a:7–8. Two bundles together are worth one peruta, so each is taken as half a peruta. Half a peruta is not theft, so the rest need not be returned; but returning half a peruta does not fulfil the commandment of returning. -/
namespace Talmud.TwoBundlesForAPeruta
open Catalog

def paragraph7 : List String := ["בעי", "רבא", "גזל", "שתי", "אגודות", "בפרוטה", "והחזיר", "לו", "אחת", "מהן", "מהו", "מי", "אמרינן", "השתא", "ליכא", "גזילה", "או", "דלמא", "הא", "לא", "הדר", "גזילה", "דהואי", "גביה"]
def paragraph8 : List String := ["הדר", "פשטה", "גזילה", "אין", "כאן", "השבה", "אין", "כאן", "אי", "גזילה", "אין", "כאן", "השבה", "יש", "כאן", "הכי", "קאמר", "אף", "על", "פי", "שגזילה", "אין", "כאן", "מצות", "השבה", "אין", "כאן"]

def words : List String := paragraph7 ++ paragraph8
abbrev isTheft (halves : Nat) : Bool := halves ≥ 2
abbrev fulfilledReturn (returnedHalves : Nat) : Bool := returnedHalves ≥ 2

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  false

theorem textualCase (t r : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 2).take 8 = ["גזל", "שתי", "אגודות", "בפרוטה", "והחזיר", "לו", "אחת", "מהן"]) ∧
    (t = 2 → r = 1 → t - r = 1 ∧ t - r < 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 41).take 10 = ["אף", "על", "פי", "שגזילה", "אין", "כאן", "מצות", "השבה", "אין", "כאן"]) ∧
    (isTheft 1 = false ∧ isTheft 2 = true ∧ fulfilledReturn 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoBundlesForAPeruta
