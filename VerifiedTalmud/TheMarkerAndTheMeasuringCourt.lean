import VerifiedTalmud.Catalog
/-! 9:1:5. The opening subject adds emissaries before the words for court. The same court phrase recurs without the word for emissaries. The final verb gives the purpose of marking. -/
namespace Talmud.TheMarkerAndTheMeasuringCourt
open Catalog

def words : List String := ["תַּנֵּי.", "כֵּיצַד", "הָיוּ", "עוֹשִׂין.", "שְׁלוּחֵי", "בֵית", "דִּין", "יוֹצְאִין", "וּמְלַקְּטִין", "אֶת", "סִימָנָיו", "וְקוֹבְרִים", "אוֹתוֹ.", "וּמְצַיְינִין", "עַל", "קִבְרוֹ", "כְּדֵי", "שֶׁיֵּצְאוּ", "בֵית", "דִּין", "מִלִּישְׁכַּת", "הַגָּזִית", "וְיָמוֹדוּ."]

abbrev agents435 := (words.drop 4).take 3
abbrev court435 := (words.drop 18).take 2

theorem textualCase  :
    ((words.drop 4).take 9 = ["שְׁלוּחֵי", "בֵית", "דִּין", "יוֹצְאִין", "וּמְלַקְּטִין", "אֶת", "סִימָנָיו", "וְקוֹבְרִים", "אוֹתוֹ."]) ∧
    (agents435 = ["שְׁלוּחֵי","בֵית","דִּין"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 13).take 10 = ["וּמְצַיְינִין", "עַל", "קִבְרוֹ", "כְּדֵי", "שֶׁיֵּצְאוּ", "בֵית", "דִּין", "מִלִּישְׁכַּת", "הַגָּזִית", "וְיָמוֹדוּ."]) ∧
    (agents435.drop 1 = court435 ∧ words.getLast? = some "וְיָמוֹדוּ.") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheMarkerAndTheMeasuringCourt
