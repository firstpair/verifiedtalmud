import VerifiedTalmud.Catalog
/-! 105a:11. Take three threads at the start of a web and one added to existing cloth, as the first opinion states. The Sages give two threads in both situations. -/
namespace Talmud.WeavingThreadMeasures
open Catalog

def words : List String := ["תניא", "האורג", "ג'", "חוטין", "בתחילה", "ואחד", "על", "האריג", "חייב", "וחכמים", "אומרים", "בין", "בתחילה", "בין", "בסוף", "שיעורן", "ב'", "חוטין", "ובשפה", "ב'", "חוטין", "ברוחב", "ג'", "בתי", "נירין", "הא", "למה", "זה", "דומה", "לאורג", "צלצול", "קטן", "ב'", "חוטין", "ברוחב", "ג'", "בתי", "נירין", "והאורג", "ג'", "חוטין", "בתחילה", "ואחד", "על", "האריג", "חייב", "סתמא", "כר\"א"]

theorem textualCase (s w : Nat) :
    ((words.drop 5).take 4 = ["ואחד", "על", "האריג", "חייב"]) ∧
    (s = 3 → w = 1 → w < s ∧ s - w = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b : Nat) :
    ((words.drop 11).take 5 = ["בין", "בתחילה", "בין", "בסוף", "שיעורן"]) ∧
    (a = 2 → b = 2 → a = b ∧ 1 < a ∧ b < 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.WeavingThreadMeasures
