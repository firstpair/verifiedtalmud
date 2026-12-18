import VerifiedTalmud.Catalog
/-! 43b:7. The flag says whether he was sold to gentiles or abroad. He goes free. -/
namespace Talmud.SlaveSoldToGentiles
open Catalog

def words : List String := ["מתני׳", "המוכר", "עבדו", "לעובדי", "כוכבים", "או", "לחוצה", "לארץ", "יצא", "בן", "חורין:"]

abbrev freed2517 (toGentileOrAbroad : Bool) : Bool := toGentileOrAbroad

theorem textualCase  :
    ((words.drop 1).take 7 = ["המוכר", "עבדו", "לעובדי", "כוכבים", "או", "לחוצה", "לארץ"]) ∧
    (freed2517 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 3 = ["יצא", "בן", "חורין:"]) ∧
    (freed2517 true = true ∧ freed2517 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SlaveSoldToGentiles
