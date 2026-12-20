import VerifiedTalmud.Catalog
/-! 10:7:1, 10:7:3. Assume the overlying windows and the narrow mouth in the discussion. Treat height as the only remaining comparison. For the cistern, measure the rim and leave the question about depth separate. Take ten and four as competing minima for the same contested measurement in the two-user case. The reply invokes the public domain. Do not assign these views to the named speakers of the preceding discussion. -/
namespace Talmud.CisternAndPublicHeap
open Catalog

def paragraph1 : List String := ["משנה:", "בּוֹר", "בִּרְשׁוּת", "הָרַבִּים", "וְחֻלְיָיתוֹ", "גָבוֹהַּ", "עֲשָׂרָה", "טְפָחִים", "חַלּוֹן", "שֶׁעַל", "גַּבָּיו", "מְמַלִּין", "מִמֶּנּוּ", "בַשַּׁבָּת.", "אַשְׁפּוֹת", "בִרְשׁוּת", "הָרַבִּים", "גָּבוֹהַּ", "עֲשָׂרָה", "טְפָחִים", "חַלּוֹן", "שֶׁעַל", "גַּבָּהּ", "שׁוֹפְכִין", "לְתוֹכָהּ", "מַיִם", "בַּשַּׁבָּת:"]
def paragraph3 : List String := ["הָיוּ", "שְׁנַיִם.", "תְּרֵין", "אֲמוֹרִין.", "חַד", "אָמַר.", "עֲשָׂרָה.", "וְחוֹרָן", "אָמַר.", "אַרְבָּעָה.", "מְתִיב", "מָאן", "דָּמַר", "עֲשָׂרָה", "לְמָאן", "דָּמַר", "אַרְבָּעָה.", "לֹא", "נִמְצְאוּ", "שְׁתֵּי", "רְשׁוּיוֹת", "מִשְׁתַּמְּשׁוֹת", "בִּרְשׁוּת", "אַחַת.", "אָמַר", "לֵיהּ.", "רְשׁוּת", "הָרַבִּים", "מְבַטֶּלֶת."]
def context10s7p2 : List String := ["הלכה:", "פיס׳.", "אֵין", "אַתְּ", "רוֹאֶה", "עָמוֹק", "כְּגָבוֹהַּ.", "שֶׁאֵין", "בְּפִיו", "רוֹחַב", "אַרְבָּעָה.", "עַד", "כְּדוֹן", "בְּסָתוּם.", "הָיָה", "מוּפְלַג.", "רַב", "וּשְׁמוּאֵל.", "חַד", "אָמַר.", "נוֹתֵן", "נֶסֶר.", "וְחַד", "אָמַר.", "נוֹעֵץ", "קָנֶה.", "וְלָא", "יָדְעִינָן", "מָאן", "מַר", "דָּא", "וּמָאן", "מַר", "דָּא.", "מִן", "מַה", "דְתַנֵּי", "שְׁמוּאֵל.", "לְמַעֲלָה", "מֵעֲשָׂרָה", "שְׁבוּת", "הוּא", "דֵּין", "אָמַר.", "נוֹתֵן", "נֶסֶר."]
def words : List String := paragraph1 ++ paragraph3

def clears (measure cutoff : Nat) := cutoff ≤ measure

theorem oneWindow (rim heap : Nat) :
    ((context10s7p2.drop 2).take 5 = ["אֵין", "אַתְּ", "רוֹאֶה", "עָמוֹק", "כְּגָבוֹהַּ."] ∧
     (context10s7p2.drop 7).take 4 = ["שֶׁאֵין", "בְּפִיו", "רוֹחַב", "אַרְבָּעָה."] ∧
     (words.drop 4).take 10 = ["וְחֻלְיָיתוֹ", "גָבוֹהַּ", "עֲשָׂרָה", "טְפָחִים", "חַלּוֹן", "שֶׁעַל", "גַּבָּיו", "מְמַלִּין", "מִמֶּנּוּ", "בַשַּׁבָּת."] ∧
     (words.drop 14).take 6 = ["אַשְׁפּוֹת", "בִרְשׁוּת", "הָרַבִּים", "גָּבוֹהַּ", "עֲשָׂרָה", "טְפָחִים"]) ∧
    ((clears rim 10 ∧ clears heap 10) ↔ 10 ≤ min rim heap) := by
  refine ⟨by decide, ?_⟩
  unfold clears
  omega

theorem anonymousLimits (x : Nat) :
    ((words.drop 27).take 10 = ["הָיוּ", "שְׁנַיִם.", "תְּרֵין", "אֲמוֹרִין.", "חַד", "אָמַר.", "עֲשָׂרָה.", "וְחוֹרָן", "אָמַר.", "אַרְבָּעָה."] ∧
     (words.drop 53).take 3 = ["רְשׁוּת", "הָרַבִּים", "מְבַטֶּלֶת."]) ∧
    ((clears x 4 ∧ ¬ clears x 10) ↔ 4 ≤ x ∧ x < 10) := by
  refine ⟨by decide, ?_⟩
  unfold clears
  omega

end Talmud.CisternAndPublicHeap
