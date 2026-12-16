import VerifiedTalmud.Catalog
/-! 4a:1. Rabbi Akiva’s reading starts on 3b. The crop year for plowing denotes the year benefiting from that work. Only adjacent years are modeled. Eighth-year reaping concerns produce of the seventh year. The two extensions share a crop year even though the work dates differ. -/
namespace Talmud.AcrossBothEdgesOfTheSeventhYear
open Catalog

def words : List String := ["שנכנס", "לשביעית", "וקציר", "של", "שביעית", "שיצא", "למוצאי", "שביעית"]

abbrev extension728 (work crop : Nat) := crop = 7 ∧ (work = 6 ∨ work = 8)

theorem textualCase (work crop : Nat) :
    ((words.drop 0).take 2 = ["שנכנס", "לשביעית"]) ∧
    (work < 7 → (extension728 work crop ↔ work = 6 ∧ crop = 7)) := by
  refine ⟨by decide, ?_⟩
  unfold extension728
  omega

theorem consequence (c : Nat) :
    ((words.drop 2).take 6 = ["וקציר", "של", "שביעית", "שיצא", "למוצאי", "שביעית"]) ∧
    ((extension728 6 c ∧ extension728 8 c) ↔ c = 7) := by
  refine ⟨by decide, ?_⟩
  unfold extension728
  omega

end Talmud.AcrossBothEdgesOfTheSeventhYear
