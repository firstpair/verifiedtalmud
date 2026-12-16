import VerifiedTalmud.Catalog
/-! 80b:10. For the man specified here, distinguish intercourse from ḥalitza. The inference concerns disqualification from the priesthood. The inference excludes another man. The reply on 81a extends the consequence to him as well. Isolate the sole point of disagreement. -/
namespace Talmud.TheTentativeInferenceFromTheYavam
open Catalog

def words : List String := ["הסריס", "שחלץ", "ליבמתו", "לא", "פסלה", "כו':", "טעמא", "דבעלה", "הוא", "הא", "אחר", "לא"]

abbrev inferred948 (relations yavam : Bool) := relations && yavam
abbrev broader948 (relations : Bool) := relations

theorem textualCase (r : Bool) :
    ((words.drop 0).take 5 = ["הסריס", "שחלץ", "ליבמתו", "לא", "פסלה"] ∧
     (words.drop 6).take 3 = ["טעמא", "דבעלה", "הוא"]) ∧
    (inferred948 r true = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r y : Bool) :
    ((words.drop 9).take 3 = ["הא", "אחר", "לא"]) ∧
    (inferred948 r y ≠ broader948 r ↔ r = true ∧ y = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases y <;> decide

end Talmud.TheTentativeInferenceFromTheYavam
