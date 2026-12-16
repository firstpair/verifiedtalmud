import VerifiedTalmud.Catalog
/-! 11:1:1. Evaluate the orphans in their role as providers only. The first coordinate records their right to her work and the second a duty derived from inheriting her ketubah. Index the two roles separately. An heir of her ketubah has the duty independently of the source of support. -/
namespace Talmud.TheWidowsWorkAndTheBurialObligation
open Catalog

def words : List String := ["משנה:", "אַלְמָנָה", "נִיזּוֹנֶת", "מִנִּיכְסִי", "יְתוֹמִין", "וּמַעֲשֶׂה", "יָדֶיהָ", "שֶׁלָּהֶן", "וְאֵינָן", "חַיָיבִין", "בִּקְבוּרָתָהּ.", "יוֹרְשֶׁיהָ", "הַיּוֹרְשִׁים", "כְתוּבָּתָהּ", "חַיָיבִין", "בִּקְבוּרָתָהּ."]

abbrev duties1079 (supports inherits : Bool) := (supports, inherits)

theorem textualCase (s : Bool) :
    ((words.drop 1).take 10 = ["אַלְמָנָה", "נִיזּוֹנֶת", "מִנִּיכְסִי", "יְתוֹמִין", "וּמַעֲשֶׂה", "יָדֶיהָ", "שֶׁלָּהֶן", "וְאֵינָן", "חַיָיבִין", "בִּקְבוּרָתָהּ."]) ∧
    ((duties1079 s false).1 ≠ (duties1079 s false).2 ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    ((words.drop 11).take 5 = ["יוֹרְשֶׁיהָ", "הַיּוֹרְשִׁים", "כְתוּבָּתָהּ", "חַיָיבִין", "בִּקְבוּרָתָהּ."]) ∧
    ((duties1079 s true).2 = true ∧ (duties1079 s true).2 ≠ (duties1079 s false).2) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TheWidowsWorkAndTheBurialObligation
