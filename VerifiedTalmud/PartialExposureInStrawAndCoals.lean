import VerifiedTalmud.Catalog
/-! 2:4:6. Measure the fig or flatbread in discrete parts. A positive uncovered remainder suffices in either example. Assuming coverage cannot exceed the whole, failure of this test means full concealment. -/
namespace Talmud.PartialExposureInStrawAndCoals
open Catalog

def words : List String := ["תַּנֵּי.", "פַּגָּה", "שֶׁטְּמָנָהּ", "בְּתֶבֶן", "וַחֲרָרָה", "שֶׁטְּמָנָהּ", "בִּגְחָלִים.", "אִם", "הָיוּ", "מִקְצָתָן", "מְגוּלִּין", "נִיטָּלִין", "בַּשַּׁבָּת.", "וְאִם", "לָאו", "אֵין", "נִיטָּלִין."]

abbrev take408 (total covered : Nat) := covered < total

theorem textualCase (n c : Nat) :
    ((words.drop 1).take 12 = ["פַּגָּה", "שֶׁטְּמָנָהּ", "בְּתֶבֶן", "וַחֲרָרָה", "שֶׁטְּמָנָהּ", "בִּגְחָלִים.", "אִם", "הָיוּ", "מִקְצָתָן", "מְגוּלִּין", "נִיטָּלִין", "בַּשַּׁבָּת."]) ∧
    (take408 n c ↔ 0 < n-c) := by
  refine ⟨by decide, ?_⟩
  unfold take408
  omega

theorem consequence (n c : Nat) :
    ((words.drop 13).take 4 = ["וְאִם", "לָאו", "אֵין", "נִיטָּלִין."]) ∧
    (c ≤ n → (¬ take408 n c ↔ c = n)) := by
  refine ⟨by decide, ?_⟩
  unfold take408
  omega

end Talmud.PartialExposureInStrawAndCoals
