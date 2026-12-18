import VerifiedTalmud.Catalog
/-! 42b:13. The flags say whether the drinker is sick or pregnant. It loosens the constipated and binds the loose. -/
namespace Talmud.ZitomDanger
open Catalog

def words : List String := ["תרו", "להו", "וקלו", "להו", "וטחני", "להו", "ושתו", "להו", "מדיבחא", "ועד", "עצרתא", "דקמיט", "מרפי", "ליה", "ודרפי", "מקמיט", "ליה", "לחולה", "ולאשה", "עוברה", "סכנתא:"]

abbrev danger2327 (sick pregnant : Bool) := sick || pregnant

theorem textualCase (s p : Bool) :
    ((words.drop 17).take 4 = ["לחולה", "ולאשה", "עוברה", "סכנתא:"]) ∧
    (danger2327 s p = true ↔ s = true ∨ p = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases p <;> decide

theorem consequence  :
    ((words.drop 11).take 6 = ["דקמיט", "מרפי", "ליה", "ודרפי", "מקמיט", "ליה"]) ∧
    (danger2327 false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ZitomDanger
