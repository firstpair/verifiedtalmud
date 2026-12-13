import VerifiedTalmud.Catalog
/-! 105a:1. Limit the speakers to Rabbi Dosa and Rabban Yoḥanan ben Zakkai. The first endorses the two-stage requirement and the second agrees with Ḥanan. A waiver means the position does not require the oath at this stage. No inference is made from failure to take an oath. -/
namespace Talmud.DosaOathTiming
open Catalog

def words : List String := ["תשבע", "בסוף", "ולא", "תשבע", "בתחלה", "נחלקו", "עליו", "בני", "כהנים", "גדולים", "ואמרו", "תשבע", "בתחלה", "ובסוף", "אמר", "רבי", "דוסא", "בן", "הרכינס", "כדבריהם", "אמר", "רבן", "יוחנן", "בן", "זכאי", "יפה", "אמר", "חנן", "לא", "תשבע", "אלא", "בסוף:"]

def requiresOath (p : Person) (finalStage : Bool) := finalStage = true ∨ p = «rabbi-dosa-b-harkinas»

def inPassage (p : Person) : Bool :=
  if p = «rabbi-dosa-b-harkinas» then decide ((words.drop 16).take 1 = ["דוסא"]) else
  if p = «rabban-yochanan-b-zakkai» then decide ((words.drop 22).take 1 = ["יוחנן"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-dosa-b-harkinas» = true ∧
     inPassage «rabban-yochanan-b-zakkai» = true ∧
     (words.drop 11).take 3 = ["תשבע", "בתחלה", "ובסוף"] ∧
     (words.drop 15).take 5 = ["רבי", "דוסא", "בן", "הרכינס", "כדבריהם"] ∧
     (words.drop 28).take 4 = ["לא", "תשבע", "אלא", "בסוף:"]) ∧
    ((requiresOath «rabbi-dosa-b-harkinas» s ↔ requiresOath «rabban-yochanan-b-zakkai» s) ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> simp [requiresOath] <;> decide

theorem consequence (p : Person) (s : Bool) :
    (inPassage «rabbi-dosa-b-harkinas» = true ∧
     inPassage «rabban-yochanan-b-zakkai» = true ∧
     (words.drop 25).take 3 = ["יפה", "אמר", "חנן"] ∧
     (words.drop 28).take 4 = ["לא", "תשבע", "אלא", "בסוף:"]) ∧
    ((p = «rabbi-dosa-b-harkinas» ∨ p = «rabban-yochanan-b-zakkai») → (¬ requiresOath p s ↔ p = «rabban-yochanan-b-zakkai» ∧ s = false)) := by
  refine ⟨by decide, ?_⟩
  rintro (rfl | rfl) <;> cases s <;> simp [requiresOath] <;> decide

end Talmud.DosaOathTiming
