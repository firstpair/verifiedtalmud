import VerifiedTalmud.Catalog
/-! 15b:3. Measure the flesh and sacrificial portions of a burnt offering in common units. The threshold is one olive-bulk. Hold the other conditions for each listed liability fixed. Only the quantity test is shared. -/
namespace Talmud.CombiningFleshAndSacrificialPortions
open Catalog

def words : List String := ["תנינא", "להא", "דתנו", "רבנן", "עולות", "ואימורים", "מצטרפין", "לכזית", "להעלותן", "בחוץ", "ולחייב", "עליהן", "משום", "פיגול", "ונותר", "וטמא"]

abbrev joins (meat fat olive : Nat) : Prop := olive ≤ meat + fat

theorem textualCase (m f t : Nat) :
    ((words.drop 4).take 6 = ["עולות", "ואימורים", "מצטרפין", "לכזית", "להעלותן", "בחוץ"]) ∧
    (joins m f t ↔ t-m ≤ f) := by
  refine ⟨by decide, ?_⟩
  unfold joins; omega

theorem consequence (m f x t : Nat) :
    ((words.drop 6).take 2 = ["מצטרפין", "לכזית"] ∧
     (words.drop 10).take 6 = ["ולחייב", "עליהן", "משום", "פיגול", "ונותר", "וטמא"]) ∧
    (joins (m+x) f t ↔ joins m (f+x) t) := by
  refine ⟨by decide, ?_⟩
  unfold joins; omega

end Talmud.CombiningFleshAndSacrificialPortions
