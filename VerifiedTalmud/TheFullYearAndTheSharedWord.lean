import VerifiedTalmud.Catalog
/-! 31b:10. Model the proposed contrast between the full-year wording for houses and its absence for lambs. The shared year expression supplies the bridge when the interpretive transfer is accepted. -/
namespace Talmud.TheFullYearAndTheSharedWord
open Catalog

def words : List String := ["הא", "תו", "למה", "לי", "היינו", "הך", "מהו", "דתימא", "התם", "דכתיב", "תמימה", "הכא", "דלא", "כתיב", "תמימה", "לא", "קמ\"ל", "דשנה", "שנה", "מהדדי", "גמרי:"]

abbrev include72 (explicitFull sharedYear transfer : Bool) := explicitFull || (sharedYear && transfer)

theorem textualCase (s : Bool) :
    ((words.drop 8).take 8 = ["התם", "דכתיב", "תמימה", "הכא", "דלא", "כתיב", "תמימה", "לא"]) ∧
    (include72 true s false = true ∧ include72 false s false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s t : Bool) :
    ((words.drop 16).take 5 = ["קמ\"ל", "דשנה", "שנה", "מהדדי", "גמרי:"]) ∧
    ((include72 true s t = include72 false s t) ↔ s = true ∧ t = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases t <;> decide

end Talmud.TheFullYearAndTheSharedWord
