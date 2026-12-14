import VerifiedTalmud.Catalog
/-! 4:4:3. The three flags say he married her definitively, had intercourse, and claimed she was not a virgin. He is liable only when all three hold. The flags say the woman is waiting for her levir or only preliminarily married. The repeated “I took” excludes both, so the law covers only a wife who is neither. -/
namespace Talmud.SlanderOfTheNewBride
open Catalog

def words : List String := ["כְּתִיב", "כִּי", "יִקַּח", "אִישׁ", "אִשָּׁה", "וּבָא", "עָלֶיהָ", "וּשְׂנֵאָהּ.", "לְעוֹלָם", "אֵינוֹ", "חַיָיב", "עַד", "שֶׁיִּכְנוֹס", "וְיִבְעוֹל", "וְיִטְעוֹן", "טַעֲנַת", "בְּתוּלִים.", "וְשָׂם", "לָהּ", "עֲלִילוֹת", "דְּבָרִים.", "יָכוֹל", "אֲפִילוּ", "הִקְדִּיחָה", "לוֹ", "אֶת", "הַתַּבְשִׁיל.", "נֶאֱמַר", "כָּאן", "עֲלִילוֹת", "דְּבָרִים", "וּלְמַטָּן", "נֶאֱמַר", "עֲלִילוֹת", "דְּבָרִים.", "מַה", "עֲלִילוֹת", "דְּבָרִים", "לְמַטָּן", "זְנוּת", "אַף", "לְמַעֲלָן", "זְנוּת.", "אִי", "מַה", "עֲלִילוֹת", "דְּבָרִים", "שֶׁלְּמַטָּן", "מִמְּקוֹם", "בְּתוּלִין", "אַף", "כָּאן.", "מְנַיִין", "אֲפִילוּ", "בָא", "עָלֶיהָ", "בִיאָה", "אֲחֶרֶת.", "תַּלמוּד", "לוֹמַר", "וְהוֹצִיא", "עָלֶיהָ", "שֵׁם", "רָע.", "מִכָּל", "מָקוֹם.", "וְאָמַר", "אֶת", "הָאִשָּׁה", "הַזֹּאת", "לָקַחְתִי", "וָאֶקְרַב", "אֵלֶיהָ.", "פְּרָט", "לְיִיעוּדִין.", "לָקַחְתִּי.", "פְּרָט", "לְשׁוֹמֶרֶת", "יָבָם.", "לָקַחְתִּי.", "פְּרָט", "לָאֲרוּסָה."]

abbrev slanderLiable (married intercourse virginityClaim : Bool) : Bool := married && intercourse && virginityClaim
abbrev coveredWife (waitingForLevir onlyBetrothed : Bool) : Bool := !(waitingForLevir || onlyBetrothed)

theorem textualCase (m i c : Bool) :
    ((words.drop 9).take 7 = ["אֵינוֹ", "חַיָיב", "עַד", "שֶׁיִּכְנוֹס", "וְיִבְעוֹל", "וְיִטְעוֹן", "טַעֲנַת"]) ∧
    (slanderLiable m i c = true ↔ m = true ∧ i = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases i <;> cases c <;> decide

theorem consequence (w b : Bool) :
    ((words.drop 76).take 2 = ["פְּרָט", "לְשׁוֹמֶרֶת"]) ∧
    (coveredWife w b = true ↔ w = false ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases b <;> decide

end Talmud.SlanderOfTheNewBride
