import VerifiedTalmud.Catalog
/-! 8:9:1. In the stated replacement obligation, hold windows fixed and assume no consent. A different size or number of dwellings fails the comparison even when the change is an increase. Keep size and number of dwellings fixed. In the window example mutual consent permits both adding and removing. -/
namespace Talmud.ReplacementOfALeasedHouse
open Catalog

def words : List String := ["משנה:", "הַמַּשְׂכִיר", "בַּיִת", "לַחֲבֵירוֹ", "וְנָפַל", "חַיָיב", "לְהַעֲמִיד", "לוֹ", "בַיִת.", "הָיָה", "קָטָן", "לֹא", "יַעֲשֶׂנּוּ", "גָדוֹל.", "גָּדוֹל", "לֹא", "יַעֲשֶׂנּוּ", "קָטָן.", "אֶחָד", "לֹא", "יַעֲשֶׂנּוּ", "שְׁנַים.", "שְׁנַיִם", "לֹא", "יַעֲשֶׂנּוּ", "אֶחָד.", "לֹא", "יִפְחוֹת", "מִן", "הַחֲלוֹנוֹת", "וְלֹא", "יוֹסִיף", "עֲלֵיהֶן", "אֶלָּא", "מִדַּעַת", "שְׁנֵיהֶן."]

def equivalent (sameSize sameCount sameWindows bothAgree : Bool) :=
  (sameSize && sameCount && sameWindows) || bothAgree

theorem textualCase (size number : Bool) :
    ((words.drop 9).take 5 = ["הָיָה", "קָטָן", "לֹא", "יַעֲשֶׂנּוּ", "גָדוֹל."] ∧
     (words.drop 18).take 4 = ["אֶחָד", "לֹא", "יַעֲשֶׂנּוּ", "שְׁנַים."]) ∧
    (equivalent size number true false = true ↔ size = true ∧ number = true) := by
  refine ⟨by decide, ?_⟩
  cases size <;> cases number <;> decide

theorem consequence (same consent : Bool) :
    ((words.drop 26).take 10 = ["לֹא", "יִפְחוֹת", "מִן", "הַחֲלוֹנוֹת", "וְלֹא", "יוֹסִיף", "עֲלֵיהֶן", "אֶלָּא", "מִדַּעַת", "שְׁנֵיהֶן."]) ∧
    (equivalent true true same consent = (same || consent)) := by
  refine ⟨by decide, ?_⟩
  cases same <;> cases consent <;> decide

end Talmud.ReplacementOfALeasedHouse
