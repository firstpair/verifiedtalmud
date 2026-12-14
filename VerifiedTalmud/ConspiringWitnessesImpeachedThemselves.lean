import VerifiedTalmud.Catalog
/-! 1:3:1. The first flag marks a rebuttal about the witnesses themselves (“you were with us”), the second one about the event (“the victim was with us”). Only the first makes them conspiring witnesses. The same flags. A rebuttal about the event contradicts the testimony but does not make them conspiring. The mishna names no one. -/
namespace Talmud.ConspiringWitnessesImpeachedThemselves
open Catalog

def words : List String := ["משנה:", "אֵין", "הָעֵדִים", "נַעֲשִׂים", "זוֹמְמִים", "עַד", "שֶׁיָּזוֹמּוּ", "אֶת", "עַצְמָן.", "כֵּיצַד", "אָמְרוּ", "מְעִידִין", "אָנוּ", "בְאִישׁ", "פְּלוֹנִי", "שֶׁהָרַג", "אֶת", "הַנֶּפֶשׁ", "אָמְרוּ", "לָהֶן", "הֵיאַךְ", "אַתֶּם", "מְעִידִים", "שֶׁהֲרֵי", "הַנֶּהֱרָג", "הַזֶּה", "אוֹ", "הַהוֹרֵג", "הַזֶּה", "עִמָּנוּ", "אוֹתוֹ", "הַיּוֹם", "בְּמָקוֹם", "פְּלוֹנִי", "אֵין", "אֵילּוּ", "זוֹמְמִין.", "אֲבָל", "אָמְרוּ", "לָהֶן", "הֵיאַךְ", "אַתֶּם", "מְעִידִין", "שֶׁהֲרֵי", "אַתֶּם", "הֲיִיתֶם", "עִמָּנוּ", "אוֹתוֹ", "הַיּוֹם", "בְּמָקוֹם", "פְּלוֹנִי", "הֲרֵי", "אֵלּוּ", "זוֹמְמִין", "וְנֶהֱרָגִין", "עַל", "פִּיהֶן:", "בָּאוּ", "אֲחֵרִים", "וְהִזִּימוּם", "בָּאוּ", "אֲחֵרִים", "וְהִזִּימוּם", "אֲפִילּוּ", "מֵאָה", "כּוּלָּם", "יֵיהָרֵגוּ.", "רִבִּי", "יְהוּדָה", "אוֹמֵר.", "איסטיסית", "הִיא", "זוֹ", "אֵינָהּ", "נֶהֱרֶגֶת", "אֶלָּא", "כַת", "הָרִאשׁוֹנָה", "בִלְבַד:"]

abbrev conspiring (aboutWitnesses aboutEvent : Bool) := aboutWitnesses && !aboutEvent

theorem textualCase (w : Bool) :
    ((words.drop 5).take 3 = ["עַד", "שֶׁיָּזוֹמּוּ", "אֶת"]) ∧
    (conspiring true false = true ∧ conspiring w true = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (e : Bool) :
    ((words.drop 34).take 2 = ["אֵין", "אֵילּוּ"]) ∧
    (conspiring false e = false ∧ conspiring true true = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.ConspiringWitnessesImpeachedThemselves
