import VerifiedTalmud.Catalog
/-! 5:1:7. This sentence uses eggs. Paragraph nine separately compares crackers to half-seah measures. Keep the local units distinct. Use one nominal half-unit per cracker. Counting whole pairs gives the nominal egg count, without asserting exact physical equality. -/
namespace Talmud.TheHalfEggComparisonForCrackers
open Catalog

def words : List String := ["וְהָדֵין", "נִיקּוּדִים", "כְּהָדָא", "חַצָּיֵי", "בֵיצִים."]

abbrev halfUnits440 (n : Nat) := n / 2

theorem textualCase  :
    ((words.drop 0).take 3 = ["וְהָדֵין", "נִיקּוּדִים", "כְּהָדָא"]) ∧
    (words.drop 3 = ["חַצָּיֵי","בֵיצִים."]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    ((words.drop 3).take 2 = ["חַצָּיֵי", "בֵיצִים."]) ∧
    (halfUnits440 (2*n) = n ∧ halfUnits440 (2*n+1) = n) := by
  refine ⟨by decide, ?_⟩
  unfold halfUnits440
  omega

end Talmud.TheHalfEggComparisonForCrackers
