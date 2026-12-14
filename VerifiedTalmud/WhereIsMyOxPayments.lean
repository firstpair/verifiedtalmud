import VerifiedTalmud.Catalog
/-! 8:3:1. The flags mark witnesses and a confession; the number is the ox’s value. Witnesses bring double payment; a confession brings the value and a fifth, with a reparation offering not modeled here. An ox brings fivefold and a sheep fourfold payment. -/
namespace Talmud.WhereIsMyOxPayments
open Catalog

def words : List String := ["משנה:", "אֵיכָן", "שׁוֹרִי", "אָמַר", "לוֹ", "אֵינִי", "יוֹדֵעַ.", "מָה", "אַתָּה", "שָׂח", "וְהוּא", "שֶׁמֵּת", "אוֹ", "נִשְׁבַּר", "אוֹ", "נִשְׁבָּה", "אוֹ", "נִגְנַב", "אוֹ", "אָבַד.", "מַשְׁבִּיעֲךָ", "אֲנִי", "וְאָמַר", "אָמֵן", "פָּטוּר.", "אֵיכָן", "שׁוֹרִי", "אָמַר", "לוֹ", "אָבַד.", "מַשְׁבִּיעֲךָ", "אֲנִי", "וְאָמַר", "אָמֵן", "וְהָעֵדִים", "מְעִידִין", "אוֹתוֹ", "שֶׁאֲכָלוֹ", "מְשַׁלֵּם", "אֶת", "הַקֶּרֶן.", "הוֹדָה", "מֵעַצְמוֹ", "מְשַׁלֵּם", "קֶרֶן", "וְחוֹמֶשׁ", "וְאָשָׁם.", "אֵיכָן", "שׁוֹרִי", "אָמַר", "לוֹ", "נִגְנַב.", "מַשְׁבִּיעֲךָ", "אֲנִי", "וְאָמַר", "אָמֵן", "וְהָעֵדִים", "מְעִידִין", "אוֹתוֹ", "שֶׁגְּנָבוֹ", "מְשַׁלֵּם", "תַּשְׁלוּמֵי", "כֶפֶל.", "הוֹדָה", "מֵעַצְמוֹ", "מְשַׁלֵּם", "קֶרֶן", "וְחוֹמֶשׁ", "וְאָשָׁם:", "אָמַר", "לְאֶחָד", "בַּשּׁוּק", "אֵיכָן", "שׁוֹרִי", "שֶׁגָּנַבְתָּ", "וְהוּא", "אוֹמֵר", "לֹא", "גָנַבְתִּי", "וְהָעֵדִים", "מְעִידִין", "אוֹתוֹ", "שֶׁגְּנָבוֹ", "מְשַׁלֵּם", "תַּשְׁלוּמֵי", "כֶפֶל.", "טָבַח", "וּמָכַר", "מְשַׁלֵּם", "תַּשְׁלוּמֵי", "אַרְבָּעָה", "וַחֲמִשָּׁה.", "רָאָה", "עֵדִים", "שֶׁמְּמַשְׁמְשִׁין", "וּבָאִין", "אָמַר", "גָּנַבְתִּי", "אֲבָל", "לֹא", "טָבַחְתִּי", "וְלֹא", "מָכַרְתִּי", "אֵינוֹ", "מְשַׁלֵּם", "אֶלָּא", "קֶרֶן:"]

abbrev paysAfterOath (witnesses confessed : Bool) (value : Nat) : Nat := if witnesses then 2 * value else if confessed then value + value / 5 else 0
abbrev slaughteredPays (ox : Bool) (value : Nat) : Nat := if ox then 5 * value else 4 * value

theorem textualCase  :
    ((words.drop 56).take 7 = ["וְהָעֵדִים", "מְעִידִין", "אוֹתוֹ", "שֶׁגְּנָבוֹ", "מְשַׁלֵּם", "תַּשְׁלוּמֵי", "כֶפֶל."]) ∧
    (paysAfterOath true false 100 = 200 ∧ paysAfterOath false true 100 = 120) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 86).take 6 = ["טָבַח", "וּמָכַר", "מְשַׁלֵּם", "תַּשְׁלוּמֵי", "אַרְבָּעָה", "וַחֲמִשָּׁה."]) ∧
    (slaughteredPays true 10 = 50 ∧ slaughteredPays false 10 = 40) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhereIsMyOxPayments
