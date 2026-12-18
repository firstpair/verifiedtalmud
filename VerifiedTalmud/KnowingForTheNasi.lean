import VerifiedTalmud.Catalog
/-! 26a:28. Derive the Nasi from the individual and the community. A refutation needs a feature they lack that the individual shares. The individual shows the feature does not matter, since he too is outside it. -/
namespace Talmud.KnowingForTheNasi
open Catalog

def words : List String := ["לא", "נכתוב", "גבי", "נשיא", "ותיתי", "מידיעה", "דיחיד", "וצבור", "מאי", "פרכת", "אי", "משום", "דאינן", "בשמיעת", "הקול", "יחיד", "יוכיח", "דאינו", "בשמיעת", "הקול"]

abbrev refutes2365 (feature sharedByIndividual : Bool) : Bool := feature && !sharedByIndividual

theorem textualCase  :
    ((words.drop 0).take 8 = ["לא", "נכתוב", "גבי", "נשיא", "ותיתי", "מידיעה", "דיחיד", "וצבור"]) ∧
    (refutes2365 true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 15).take 5 = ["יחיד", "יוכיח", "דאינו", "בשמיעת", "הקול"]) ∧
    (refutes2365 true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.KnowingForTheNasi
