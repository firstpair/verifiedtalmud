import VerifiedTalmud.Catalog
/-! 1:4:5. Follow the aligned gloss about clinging material. Count units removed from the initial amount and assume no more can be removed than was attached. Assume no new material adheres between passes. The second must cover exactly the remainder when both counts are feasible and the first pass is incomplete. -/
namespace Talmud.CleaningOnionsAndRemovingAdheringMatter
open Catalog

def words : List String := ["הַבְּצָלִים", "מִשֶּׁיְּפַקֵּלוּ.", "מִן", "דוּ", "יָרִים", "פּוֹדַגְרָה."]

abbrev clear1106 (attached removed : Nat) := attached - removed = 0

theorem textualCase (a r : Nat) :
    ((words.drop 0).take 6 = ["הַבְּצָלִים", "מִשֶּׁיְּפַקֵּלוּ.", "מִן", "דוּ", "יָרִים", "פּוֹדַגְרָה."]) ∧
    (r ≤ a → (clear1106 a r ↔ r = a)) := by
  refine ⟨by decide, ?_⟩
  unfold clear1106
  omega

theorem consequence (a r s : Nat) :
    ((words.drop 2).take 4 = ["מִן", "דוּ", "יָרִים", "פּוֹדַגְרָה."]) ∧
    (r < a → r+s ≤ a → (clear1106 a (r+s) ↔ s = a-r)) := by
  refine ⟨by decide, ?_⟩
  unfold clear1106
  omega

end Talmud.CleaningOnionsAndRemovingAdheringMatter
