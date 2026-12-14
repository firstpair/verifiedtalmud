import VerifiedTalmud.Catalog
/-! 3:12:2. The first flag marks a child who knows how to shake it; the second marks a minor. The first two flags mark a child who guards his hands and one who guards his body; the third asks about pure food touching his body rather than his hands. -/
namespace Talmud.MinorsDutiesByCapacity
open Catalog

def words : List String := ["הלכה:", "יוֹדֵעַ", "לְנַעְנֵעַ", "חַיָיב", "בְּלוּלָב.", "יוֹדֵעַ", "לְהִתְעַטֵּף", "חַיָיב", "בַּצִּיצִית.", "יוֹדֵעַ", "לְדַבֵּר", "אָבִיו", "מְלַמְּדוֹ", "לְשׁוֹן", "תּוֹרָה.", "יוֹדֵעַ", "לִשְׁמוֹר", "אֶת", "יָדָיו", "אוֹכְלִין", "עַל", "יָדָיו", "תְּרוּמָה.", "אֶת", "גּוּפוֹ", "אוֹכְלִין", "עַל", "גּוּפוֹ", "טָהֳרוֹת.", "אֲבָל", "אֵינוֹ", "עוֹבֵר", "לִפְנֵי", "הַתֵּיבָה", "וְאֵינוֹ", "נוֹשֵׂא", "אֶת", "כַּפָּיו", "וְאֵינוֹ", "עוֹמֵד", "עַל", "הַדּוּכָן", "עַד", "שֶׁיִּתְמָלֵא", "זְקָנוֹ.", "רִבִּי", "אוֹמֵר.", "וְכוּלְּהֵם", "מִבֶּן", "עֶשְׂרִים", "שָׁנָה", "וּמַעֲלָה.", "שֶׁנֶּאֱמַר", "וַיַּעֲמִידוּ", "אֶת", "הַלְוִיִּם", "מִבֶּן", "עֶשְׂרִים", "שָׁנָה", "וָמַעְלָה", "לְנַצֵּחַ", "עַל", "מְלֶאכֶת", "בֵּית", "יְי."]

abbrev lulavDuty (knowsToShake minor : Bool) : Bool := knowsToShake || !minor
abbrev pureFoodOn (guardsHands guardsBody forBody : Bool) : Bool := if forBody then guardsBody else guardsHands

theorem textualCase (k : Bool) :
    ((words.drop 1).take 3 = ["יוֹדֵעַ", "לְנַעְנֵעַ", "חַיָיב"]) ∧
    (lulavDuty k true = true ↔ k = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (h b : Bool) :
    ((words.drop 15).take 7 = ["יוֹדֵעַ", "לִשְׁמוֹר", "אֶת", "יָדָיו", "אוֹכְלִין", "עַל", "יָדָיו"]) ∧
    (pureFoodOn h b false = h ∧ pureFoodOn h b true = b) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases b <;> decide

end Talmud.MinorsDutiesByCapacity
