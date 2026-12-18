import VerifiedTalmud.Catalog
/-! 70b:8. She fell from the roof and died. That the man was a slave; the flag says whether it was proclaimed. -/
namespace Talmud.ProclaimedASlave
open Catalog

def words : List String := ["נפלה", "מאיגרא", "ומיתה", "אכרוז", "עליה", "דעבדא", "הוא"]

abbrev slave2535 (proclaimed : Bool) : Bool := proclaimed

theorem textualCase  :
    ((words.drop 0).take 3 = ["נפלה", "מאיגרא", "ומיתה"]) ∧
    (slave2535 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 4 = ["אכרוז", "עליה", "דעבדא", "הוא"]) ∧
    (slave2535 true = true ∧ slave2535 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ProclaimedASlave
