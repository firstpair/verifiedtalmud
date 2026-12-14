import VerifiedTalmud.Catalog
/-! 4:1:11. Their abstaining from work on the intermediate days does not lessen the joy of the festival. The first flag marks abstaining from work, the second that it lessens the festival’s joy. -/
namespace Talmud.FishermenOfTiberias
open Catalog

def words : List String := ["וְלֹא", "סוֹף", "דָּבָר", "פֶּסַח.", "אֶלָּא", "אֲפִילוּ", "מִנְהָג", "קִיבְּלוּ", "עֲלֵיהֶן", "חַרְמֵי", "טִיבֵּרִיָּה", "וּגְרוֹסֵי", "צִיפּוֹרִי", "דְּשׁוּשֵׁי", "עַכּוֹ.", "שֶׁלֹּא", "לַעֲשׂוֹת", "מְלָאכָה", "בְחוֹלוֹ", "שֶׁלְמוֹעֵד.", "נִיחָא", "גְּרוֹסֵי", "צִפּוֹרִין", "דְּשׁוּשֵׁי", "עַכּוֹ.", "חַרְמֵי", "טִיבֵּרִיָּה", "וְאֵינָן", "מְמָעֲטִין", "בְּשִׂמְחַת", "הָרֶגֶל.", "צָד", "הוּא", "בְחַכָּה", "צָד", "הוּא", "בְמִכְמוֹרֶת.", "אֲפִילוּ", "כֵן", "אֵינָן", "מְמָעֲטִין", "בְּשִׂמְחַת", "הָרֶגֶל.", "רִבִּי", "אִימִּי", "מֵיקַל", "לוֹן.", "שֶׁהֵן", "מְמָעֲטִין", "בְּשִׂמְחַת", "הָרֶגֶל."]

abbrev praiseworthy (abstainsFromWork diminishesJoy : Bool) := abstainsFromWork && !diminishesJoy

def inPassage (p : Person) : Bool :=
  if p = «rebbi-immi» then decide ((words.drop 44).take 2 = ["אִימִּי", "מֵיקַל"]) else
  false

theorem textualCase  :
    (inPassage «rebbi-immi» = true ∧
     (words.drop 20).take 4 = ["נִיחָא", "גְּרוֹסֵי", "צִפּוֹרִין", "דְּשׁוּשֵׁי"]) ∧
    (praiseworthy true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    (inPassage «rebbi-immi» = true ∧
     (words.drop 43).take 3 = ["רִבִּי", "אִימִּי", "מֵיקַל"]) ∧
    (praiseworthy a true = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.FishermenOfTiberias
