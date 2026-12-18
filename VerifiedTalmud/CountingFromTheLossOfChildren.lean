import VerifiedTalmud.Catalog
/-! 6:6:5. Use the ten-year interval from paragraph 1, in completed years. The later date is the loss of the children. Compare the two deadlines arithmetically. The explanation offered in the passage is a possible plea, and no causal claim is required. -/
namespace Talmud.CountingFromTheLossOfChildren
open Catalog

def words : List String := ["הָיוּ", "לָהּ", "בָּנִים", "וּמֵתוּ", "מוֹנָה", "מִשְּׁעַת", "מִיתָה.", "יְכוֹלָה", "הִיא", "מֵימַר.", "רוּחָא", "חָנְקָת", "בָּנֶיהָ", "דְהַהִיא", "אִיתְּתָא", "וַעֲקָרָתָהּ."]

abbrev reached1846 (start now : Nat) := start + 10 ≤ now

theorem textualCase (m d t : Nat) :
    ((words.drop 0).take 7 = ["הָיוּ", "לָהּ", "בָּנִים", "וּמֵתוּ", "מוֹנָה", "מִשְּׁעַת", "מִיתָה."]) ∧
    (m ≤ d → ((reached1846 m t ∧ ¬reached1846 d t) ↔ m + 10 ≤ t ∧ t < d + 10)) := by
  refine ⟨by decide, ?_⟩
  unfold reached1846
  omega

theorem consequence (m d : Nat) :
    ((words.drop 4).take 3 = ["מוֹנָה", "מִשְּׁעַת", "מִיתָה."] ∧
     (words.drop 7).take 3 = ["יְכוֹלָה", "הִיא", "מֵימַר."]) ∧
    (m ≤ d → (d + 10) - (m + 10) = d - m) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.CountingFromTheLossOfChildren
