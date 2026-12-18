import VerifiedTalmud.Catalog
/-! 58b:1. Stains and capacity in sela-sizes. There is an extra sela. -/
namespace Talmud.ExtraSelaOfBlood
open Catalog

def words : List String := ["מאי", "שנא", "מהא", "דתניא", "שתי", "נשים", "שנתעסקו", "בצפור", "אחד", "ואין", "בו", "אלא", "כסלע", "דם", "ונמצא", "כסלע", "על", "זו", "וכסלע", "על", "זו", "שתיהן", "טמאות", "שאני", "התם", "דאיכא", "סלע", "יתירה"]

abbrev impure2925 (stains capacity : Nat) : Bool := stains > capacity

theorem textualCase  :
    ((words.drop 4).take 10 = ["שתי", "נשים", "שנתעסקו", "בצפור", "אחד", "ואין", "בו", "אלא", "כסלע", "דם"]) ∧
    (impure2925 2 1 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 23).take 5 = ["שאני", "התם", "דאיכא", "סלע", "יתירה"]) ∧
    (impure2925 1 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ExtraSelaOfBlood
