import VerifiedTalmud.Catalog
/-! 2:1:3. Contrast the two majority practices. An invitation means the specific instruction to take the figs home, with no conclusion for a tie. Restrict to the market-majority case. The two flags denote asserting tithing and asserting personal household use. Neither is accepted on his word here. -/
namespace Talmud.AHouseholdInvitationInAMarketDistrict
open Catalog

def words : List String := ["מַתְנִיתָא", "בְּמָקוֹם", "שֶׁרוֹב", "מַכְנִיסִין", "לְבָתִּים", "אֲבָל", "בְּמָקוֹם", "שֶׁרוֹב", "מַכְנִיסִין", "לַשּׁוּק", "אֵינָן", "מְתַקְּנִין", "אֶלָּא", "דְמַאי.", "אִם", "בְּמָקוֹם", "שֶׁרוֹב", "מַכְנִיסִין", "לְבָתִּים", "כְּדָא", "דְתַנִּינָן", "טְלוּ", "וְהַכְנִיסוּ", "לְבָתֵּיכֶם", "לֹא", "יֹאכְלוּ", "מֵהֶן", "עֲרַאי.", "מִכֵּיוָן", "שֶׁאָמַר", "טוֹל", "וְהַכְנֵיס", "כְּמִי", "שֶׁאָמַר", "לוֹ", "אֲנִי", "מְעַשֵּׂר", "עַל", "יָדֶיךָ.", "אֲבָל", "בְּמָקוֹם", "שֶׁרוֹב", "מַכְנִיסִין", "לַשּׁוּק", "אֵינוֹ", "נֶאֱמָן", "לוֹמַר", "לוֹ", "עִישַּׂרְתִּי", "וְאֵינוֹ", "נֶאֱמָן", "לוֹמַר", "לוֹ", "לְתוֹךְ", "בֵּיתִי", "אֲנִי", "מַכְנִיסָן."]

abbrev assurance1107 (market invited : Bool) := !market && invited
abbrev accepted1107 (market asserted : Bool) := !market && asserted

theorem textualCase (i : Bool) :
    ((words.drop 28).take 11 = ["מִכֵּיוָן", "שֶׁאָמַר", "טוֹל", "וְהַכְנֵיס", "כְּמִי", "שֶׁאָמַר", "לוֹ", "אֲנִי", "מְעַשֵּׂר", "עַל", "יָדֶיךָ."] ∧
     (words.drop 39).take 7 = ["אֲבָל", "בְּמָקוֹם", "שֶׁרוֹב", "מַכְנִיסִין", "לַשּׁוּק", "אֵינוֹ", "נֶאֱמָן"]) ∧
    (assurance1107 false i ≠ assurance1107 true i ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (tithed home : Bool) :
    ((words.drop 39).take 18 = ["אֲבָל", "בְּמָקוֹם", "שֶׁרוֹב", "מַכְנִיסִין", "לַשּׁוּק", "אֵינוֹ", "נֶאֱמָן", "לוֹמַר", "לוֹ", "עִישַּׂרְתִּי", "וְאֵינוֹ", "נֶאֱמָן", "לוֹמַר", "לוֹ", "לְתוֹךְ", "בֵּיתִי", "אֲנִי", "מַכְנִיסָן."]) ∧
    ((accepted1107 true tithed || accepted1107 true home) = false) := by
  refine ⟨by decide, ?_⟩
  cases tithed <;> cases home <;> decide

end Talmud.AHouseholdInvitationInAMarketDistrict
