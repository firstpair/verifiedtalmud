import VerifiedTalmud.Catalog
/-! 3:1:2. Read the repeated or inclusively. Compare with a literal conjunction of the two reports. This is the sighting premise only. Each named group suffices independently for the stated premise. No ruling on the timing of the declaration is inferred. -/
namespace Talmud.EitherCourtOrCommunitySawTheMoon
open Catalog

def words : List String := ["הלכה:", "רָאוּהוּ", "בֵית", "דִּין", "וְכָל", "יִשְׂרָאֵל", "כול׳.", "כֵּינִי", "מַתְנִיתָא.", "אוֹ", "בֵית", "דִּין", "אוֹ", "כָל", "יִשְׂרָאֵל."]

abbrev witness1165 (court community : Bool) := court || community

theorem textualCase (c i : Bool) :
    ((words.drop 1).take 14 = ["רָאוּהוּ", "בֵית", "דִּין", "וְכָל", "יִשְׂרָאֵל", "כול׳.", "כֵּינִי", "מַתְנִיתָא.", "אוֹ", "בֵית", "דִּין", "אוֹ", "כָל", "יִשְׂרָאֵל."]) ∧
    (witness1165 c i ≠ (c && i) ↔ c ≠ i) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases i <;> decide

theorem consequence (i : Bool) :
    ((words.drop 9).take 6 = ["אוֹ", "בֵית", "דִּין", "אוֹ", "כָל", "יִשְׂרָאֵל."]) ∧
    (witness1165 true i = true ∧ witness1165 i true = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.EitherCourtOrCommunitySawTheMoon
