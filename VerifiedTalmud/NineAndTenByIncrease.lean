import VerifiedTalmud.Catalog
/-! 2:1:10. Model the a fortiori argument by a common minimum combined amount. The admitted pair bounds that minimum without fixing it. Increasing the second amount preserves the lower bound. Ten is a particular instance. -/
namespace Talmud.NineAndTenByIncrease
open Catalog

def words : List String := ["תִּשְׁעָה", "וַעֲשָׂרָה", "מַהוּ", "שֶׁיִּצְטָרְפוּ.", "אִיתָא", "חֲמִי", "תִּשְׁעָה", "וּשְׁלֹשָׁה", "מִצְטָרְפִין.", "תִּשְׁעָה", "וַעֲשָׂרָה", "לֹא", "כָּל", "שֶׁכֵּן."]

abbrev joins387 (minimum a b : Nat) := minimum ≤ a + b

theorem textualCase (m : Nat) :
    ((words.drop 4).take 5 = ["אִיתָא", "חֲמִי", "תִּשְׁעָה", "וּשְׁלֹשָׁה", "מִצְטָרְפִין."]) ∧
    (joins387 m 9 3 ↔ m ≤ 12) := by
  refine ⟨by decide, ?_⟩
  unfold joins387
  omega

theorem consequence (m b : Nat) :
    ((words.drop 9).take 5 = ["תִּשְׁעָה", "וַעֲשָׂרָה", "לֹא", "כָּל", "שֶׁכֵּן."]) ∧
    (joins387 m 9 3 → (3 ≤ b → joins387 m 9 b) ∧ joins387 m 9 10) := by
  refine ⟨by decide, ?_⟩
  unfold joins387
  omega

end Talmud.NineAndTenByIncrease
