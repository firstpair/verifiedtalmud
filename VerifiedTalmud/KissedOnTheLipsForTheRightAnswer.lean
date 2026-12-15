import VerifiedTalmud.Catalog
/-! 3:8:3. The first flag marks the correct answer, the second a case brought for decision. The Rebbi Yose who heard the case is left unnamed: the passage does not settle whether he is the Tanna or the Amora. Same flags. He applied Proverbs 24:26: one who answers rightly is kissed on the lips. -/
namespace Talmud.KissedOnTheLipsForTheRightAnswer
open Catalog

def words : List String := ["וּכְשֶׁבָּא", "מַעֲשֶׂה", "לִפְנֵי", "רִבִּי", "יוֹסֵי", "אָמַר", "שְׂפָתַיִם", "יִשָּׁק", "מֵשִׁיב", "דְּבָרִים", "נְכוֹחִים."]

abbrev praised (answersCorrectly caseDecided : Bool) : Bool := answersCorrectly && caseDecided

theorem textualCase (a : Bool) :
    ((words.drop 0).take 5 = ["וּכְשֶׁבָּא", "מַעֲשֶׂה", "לִפְנֵי", "רִבִּי", "יוֹסֵי"]) ∧
    (praised a true = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (c : Bool) :
    ((words.drop 6).take 5 = ["שְׂפָתַיִם", "יִשָּׁק", "מֵשִׁיב", "דְּבָרִים", "נְכוֹחִים."]) ∧
    (praised true c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.KissedOnTheLipsForTheRightAnswer
