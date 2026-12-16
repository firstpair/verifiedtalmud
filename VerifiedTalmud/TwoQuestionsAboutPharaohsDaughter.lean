import VerifiedTalmud.Catalog
/-! 76b:1–2. The royal daughter already had access to royal benefits. Even setting aside that concern, the first-generation objection survives if the population identification holds. The proposed discontinuity removes only the second ground. The Gemara raises this as a possible answer subject to further challenge. -/
namespace Talmud.TwoQuestionsAboutPharaohsDaughter
open Catalog

def paragraph1 : List String := ["הא", "לא", "צריכא", "ליה"]
def paragraph2 : List String := ["[ותיפוק", "ליה]", "דהא", "מצרית", "ראשונה", "היא", "וכי", "תימא", "הנך", "אזלי", "לעלמא", "והני", "אחריני", "נינהו"]

def words : List String := paragraph1 ++ paragraph2
abbrev objection320 (motive firstGeneration continuity : Bool) := motive || (firstGeneration && continuity)

theorem textualCase (c : Bool) :
    ((words.drop 0).take 4 = ["הא", "לא", "צריכא", "ליה"] ∧
     (words.drop 6).take 4 = ["דהא", "מצרית", "ראשונה", "היא"]) ∧
    (objection320 false true c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (m f : Bool) :
    ((words.drop 10).take 8 = ["וכי", "תימא", "הנך", "אזלי", "לעלמא", "והני", "אחריני", "נינהו"]) ∧
    (objection320 m f false = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases f <;> decide

end Talmud.TwoQuestionsAboutPharaohsDaughter
