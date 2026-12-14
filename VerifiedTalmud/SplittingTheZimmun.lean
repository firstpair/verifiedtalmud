import VerifiedTalmud.Catalog
/-! 7:4:1. The number counts the diners. Splitting is allowed from six to nine and from twenty on, so that each part keeps its own invitation. From ten to nineteen they may not split; at twenty they may, each group keeping ten. -/
namespace Talmud.SplittingTheZimmun
open Catalog

def words : List String := ["משנה:", "רַשָּׁאִין", "לֵיחָלֵק", "כו׳.", "שְׁלוֹשָׁה", "שֶׁאָכְלוּ", "כְּאַחַת", "אֵינָן", "רְשָׁאִין", "לֵיחָלֵק", "וְכֵן", "אַרְבָּעָה", "וְכֵן", "חֲמִשָּׁה.", "שִׁשָּׁה", "נֶחְלָקִין", "עַד", "עֲשָׂרָה.", "וַעֲשָׂרָה", "אֵינָן", "נֶחֱלָקִין", "עַד", "שֶׁיְּהוּ", "עֶשְׂרִים."]

abbrev maySplit (n : Nat) : Prop := (6 ≤ n ∧ n < 10) ∨ 20 ≤ n

theorem textualCase (n : Nat) :
    ((words.drop 4).take 10 = ["שְׁלוֹשָׁה", "שֶׁאָכְלוּ", "כְּאַחַת", "אֵינָן", "רְשָׁאִין", "לֵיחָלֵק", "וְכֵן", "אַרְבָּעָה", "וְכֵן", "חֲמִשָּׁה."]) ∧
    (3 ≤ n ∧ n ≤ 5 → ¬ maySplit n) := by
  refine ⟨by decide, ?_⟩
  unfold maySplit
  omega

theorem consequence (n : Nat) :
    ((words.drop 18).take 6 = ["וַעֲשָׂרָה", "אֵינָן", "נֶחֱלָקִין", "עַד", "שֶׁיְּהוּ", "עֶשְׂרִים."]) ∧
    ((10 ≤ n ∧ n < 20 → ¬ maySplit n) ∧ (n = 20 → maySplit n)) := by
  refine ⟨by decide, ?_⟩
  unfold maySplit
  omega

end Talmud.SplittingTheZimmun
