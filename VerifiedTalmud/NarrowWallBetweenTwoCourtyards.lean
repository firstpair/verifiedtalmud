import VerifiedTalmud.Catalog
/-! 76b:15. Width is in handbreadths. Below four the air of both courtyards controls the top of the wall, so nothing may be moved there. At four handbreadths the top is its own place; at three nothing may be moved even a hair’s breadth. -/
namespace Talmud.NarrowWallBetweenTwoCourtyards
open Catalog

def words : List String := ["גמ׳", "אין", "בו", "ארבעה", "מאי", "אמר", "רב", "אויר", "שתי", "רשויות", "שולטת", "בו", "לא", "יזיז", "בו", "אפילו", "מלא", "נימא"]

abbrev mayMove (width : Nat) : Bool := decide (4 ≤ width)

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 6).take 1 = ["רב"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     (words.drop 7).take 5 = ["אויר", "שתי", "רשויות", "שולטת", "בו"]) ∧
    (∀ w : Nat, w < 4 → mayMove w = false) := by
  refine ⟨by decide, ?_⟩
  intro w h
  unfold mayMove
  exact decide_eq_false (by omega)

theorem consequence  :
    (inPassage «rav» = true ∧
     (words.drop 12).take 6 = ["לא", "יזיז", "בו", "אפילו", "מלא", "נימא"]) ∧
    (mayMove 4 = true ∧ mayMove 3 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NarrowWallBetweenTwoCourtyards
