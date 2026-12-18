import VerifiedTalmud.Catalog
/-! 110a:20. Yehoyariv names the priestly watch. The question continues at 110b:1 with Jedaiah. In whole perutot, use the one-per-priest threshold from 110a:19. The contrast forces a strict size difference. Under the stated contrast, adding exactly the difference suffices. The arithmetic does not decide whether a payment made out of turn counts. -/
namespace Talmud.RavasQuestionAboutUnequalPriestlyWatches
open Catalog

def words : List String := ["בעי", "רבא", "אין", "בו", "למשמרת", "יהויריב", "ויש", "בו"]

abbrev contrast1418 (large small value : Nat) := value < large ∧ small ≤ value

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  if p = «yehoyariv» then decide ((words.drop 5).take 1 = ["יהויריב"]) else
  false

theorem textualCase (a b v : Nat) :
    (inPassage «rava» = true ∧
     inPassage «yehoyariv» = true ∧
     (words.drop 0).take 8 = ["בעי", "רבא", "אין", "בו", "למשמרת", "יהויריב", "ויש", "בו"]) ∧
    (contrast1418 a b v → b < a ∧ 1 ≤ a-v ∧ a-v ≤ a-b) := by
  refine ⟨by decide, ?_⟩
  unfold contrast1418
  omega

theorem consequence (a b v d : Nat) :
    (inPassage «rava» = true ∧
     inPassage «yehoyariv» = true ∧
     (words.drop 2).take 4 = ["אין", "בו", "למשמרת", "יהויריב"]) ∧
    (contrast1418 a b v → (a ≤ v+d ↔ a-v ≤ d)) := by
  refine ⟨by decide, ?_⟩
  unfold contrast1418
  omega

end Talmud.RavasQuestionAboutUnequalPriestlyWatches
