import VerifiedTalmud.Catalog
/-! 21a:4. Represent the day by a continuous sequence of numbered time slots ending just before the night boundary. No narrower window is imposed. Use each procedure’s proper day separately. For a day of positive length both the first and last slots qualify, and the night boundary does not. -/
namespace Talmud.TheWholeDayForTheFrankincenseVessels
open Catalog

def words : List String := ["זה", "הכלל", "דבר", "שמצותו", "ביום", "כשר", "כל", "היום:", "זה", "הכלל", "לאתויי", "מאי", "לאתויי", "סידור", "בזיכין", "וסלוק", "בזיכין"]

abbrev available147 (start finish instant : Nat) := start ≤ instant ∧ instant < finish

theorem textualCase (a b x y z : Nat) :
    ((words.drop 2).take 6 = ["דבר", "שמצותו", "ביום", "כשר", "כל", "היום:"]) ∧
    (available147 a b x → available147 a b y → x ≤ z → z ≤ y → available147 a b z) := by
  refine ⟨by decide, ?_⟩
  unfold available147; omega

theorem consequence (a b : Nat) :
    ((words.drop 12).take 5 = ["לאתויי", "סידור", "בזיכין", "וסלוק", "בזיכין"]) ∧
    (a < b → available147 a b a ∧ available147 a b (b-1) ∧ ¬ available147 a b b) := by
  refine ⟨by decide, ?_⟩
  unfold available147; omega

end Talmud.TheWholeDayForTheFrankincenseVessels
