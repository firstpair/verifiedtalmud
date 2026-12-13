import VerifiedTalmud.Catalog
/-! 2:4:9. Consider the two limits on eating from produce under work. Adding a kind test to the branch test excludes precisely the case of a different kind on the same branch. For two independent tests each enforced on its own, their verdicts disagree exactly when the combined test fails but at least one condition holds. This treats the two named varieties symmetrically. -/
namespace Talmud.TheTwoRestrictionsOnProduce
open Catalog

def words : List String := ["תַּמָּן", "תַּנִּינָן", "הָיָה", "עוֹשֶׂה", "בִּתְאֵנִים", "לֹא", "יֹאכַל", "בַּעֲנָבִים.", "בַּעֲנָבִים", "לֹא", "יֹאכַל", "בִּתְאֵנִים.", "וְתַנֵּי", "עֲלָהּ", "הָיָה", "עוֹשֶׂה", "בְּיִיחוּר", "זֶה", "לֹא", "יֹאכַל", "בְּיִיחוּר", "אַחֵר.", "וְתַנִּינָן", "הָיָה", "עוֹשֶׂה", "בִּכְלוֹסִין", "לֹא", "יֹאכַל", "בִּבְנוֹת", "שֶׁבַע.", "בִּבְנוֹת", "שֶׁבַע", "לֹא", "יֹאכַל", "בִּכְלוֹסִין", "לֹא", "כֵן", "צְרִיכָה", "אֲפִילוּ", "שְׁתֵּיהֶן", "בְּיִיחוּר", "אֶחָד."]

def sameWork (sameKind sameBranch : Bool) := sameKind && sameBranch

theorem textualCase (k b : Bool) :
    ((words.drop 2).take 6 = ["הָיָה", "עוֹשֶׂה", "בִּתְאֵנִים", "לֹא", "יֹאכַל", "בַּעֲנָבִים."] ∧
     (words.drop 14).take 8 = ["הָיָה", "עוֹשֶׂה", "בְּיִיחוּר", "זֶה", "לֹא", "יֹאכַל", "בְּיִיחוּר", "אַחֵר."] ∧
     (words.drop 38).take 4 = ["אֲפִילוּ", "שְׁתֵּיהֶן", "בְּיִיחוּר", "אֶחָד."]) ∧
    (sameWork k b ≠ b ↔ k = false ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases b <;> decide

theorem consequence (k b : Bool) :
    ((words.drop 23).take 7 = ["הָיָה", "עוֹשֶׂה", "בִּכְלוֹסִין", "לֹא", "יֹאכַל", "בִּבְנוֹת", "שֶׁבַע."] ∧
     (words.drop 30).take 5 = ["בִּבְנוֹת", "שֶׁבַע", "לֹא", "יֹאכַל", "בִּכְלוֹסִין"] ∧
     (words.drop 16).take 6 = ["בְּיִיחוּר", "זֶה", "לֹא", "יֹאכַל", "בְּיִיחוּר", "אַחֵר."]) ∧
    (k ≠ b ↔ sameWork k b = false ∧ (k = true ∨ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases b <;> decide

end Talmud.TheTwoRestrictionsOnProduce
