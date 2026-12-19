import VerifiedTalmud.Catalog
/-! 53b:4. Unnoticeable. Refuted. -/
namespace Talmud.UnnoticeableDamageRobber
open Catalog

def words : List String := ["ואי", "אמרת", "היזק", "שאינו", "ניכר", "שמיה", "היזק", "האי", "גזלן", "הוא", "ממונא", "מעליא", "בעי", "שלומי", "תיובתא"]

abbrev refuted5577 : Bool := true

theorem textualCase  :
    ((words.drop 2).take 5 = ["היזק", "שאינו", "ניכר", "שמיה", "היזק"]) ∧
    (refuted5577 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 5 = ["ממונא", "מעליא", "בעי", "שלומי", "תיובתא"]) ∧
    (refuted5577 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UnnoticeableDamageRobber
