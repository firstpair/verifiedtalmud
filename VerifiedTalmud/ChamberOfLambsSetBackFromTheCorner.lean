import VerifiedTalmud.Catalog
/-! 17a:2. The first flag says the observer comes from the north, the second that the chamber is set back from the corner along the middle of the side. A chamber in the very corner would not appear displaced. Rav Adda son of Rav Yitzḥak (רב אדא בריה דרב יצחק) has no catalog entry and is left unnamed. Because it stands in the middle of the side, one who comes from the north sees it as lying to the south, and one from the south sees it to the north, so both Mishnayot describe the same chamber. -/
namespace Talmud.ChamberOfLambsSetBackFromTheCorner
open Catalog

def words : List String := ["רב", "אדא", "בריה", "דרב", "יצחק", "אמר", "האי", "לשכה", "אקצויי", "מקציא", "ודאתי", "מצפון", "מתחזיא", "ליה", "בדרום", "ודאתי", "מדרום", "מתחזיא", "ליה", "בצפון"]

abbrev seenInSouth (comesFromNorth setBack : Bool) : Bool := comesFromNorth && setBack

theorem textualCase (c : Bool) :
    ((words.drop 6).take 4 = ["האי", "לשכה", "אקצויי", "מקציא"]) ∧
    (seenInSouth c false = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (s : Bool) :
    ((words.drop 10).take 5 = ["ודאתי", "מצפון", "מתחזיא", "ליה", "בדרום"]) ∧
    (seenInSouth true true = true ∧ seenInSouth false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ChamberOfLambsSetBackFromTheCorner
