import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 44b:1. Time starts with uninterrupted pressure. The endpoint is its last active instant. Model only the temporal distinction in Rav Mari’s answer. Take the gradual movement described in the reply as a single continuous episode. -/
namespace Talmud.ContinuousPressureAndTheWall
open Catalog

def words : List String := ["ואכתי", "צרורות", "נינהו", "אמר", "רב", "מרי", "בריה", "דרב", "כהנא", "דקאזיל", "מיניה", "מיניה"]

abbrev continuing (pressureEnd collapse : Nat) := collapse ≤ pressureEnd

def inPassage (p : Person) : Bool :=
  if p = «rav-mari-b-rav-kahana» then decide ((words.drop 4).take 5 = ["רב", "מרי", "בריה", "דרב", "כהנא"]) else
  false

theorem textualCase (e c : Nat) :
    (inPassage «rav-mari-b-rav-kahana» = true ∧
     (words.drop 0).take 3 = ["ואכתי", "צרורות", "נינהו"] ∧
     (words.drop 9).take 3 = ["דקאזיל", "מיניה", "מיניה"]) ∧
    (¬ continuing e c ↔ e < c) := by
  refine ⟨by decide, ?_⟩
  unfold continuing; omega

theorem consequence (e c t : Nat) :
    (inPassage «rav-mari-b-rav-kahana» = true ∧
     (words.drop 3).take 9 = ["אמר", "רב", "מרי", "בריה", "דרב", "כהנא", "דקאזיל", "מיניה", "מיניה"]) ∧
    (continuing e c → t ≤ c → continuing e t) := by
  refine ⟨by decide, ?_⟩
  unfold continuing; omega

end Talmud.ContinuousPressureAndTheWall
