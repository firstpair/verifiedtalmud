import VerifiedTalmud.Catalog
/-! 8:6:3. Count independent candidates in the passage’s two examples. In the house example assume none can individually occupy it as required. For the widow count eligibility before any one brother acts, without assuming multiple marriages. Assume a qualifying new betrothal, apart from the preceding exclusions discussed near Yose’s statement. Measure elapsed months from betrothal and include the endpoint at which the twelve months are complete. -/
namespace Talmud.FiveBrothersAndAnElapsedTerm
open Catalog

def words : List String := ["אֲפִילוּ", "שׁוֹמֶרֶת", "יָבָם", "לַחֲמִשָּׁה", "אַחִים.", "וְדִכְוָותָהּ", "אֲפִילוּ", "בַּיִת", "אֶחָד", "לַחֲמִשָּׁה", "אַחִין.", "תַּמָּן", "אֵין", "כָּל", "אֶחָד", "וְאֶחָד", "רָאוּי", "לֵישֵׁב", "בּוֹ.", "בְּרַם", "הָכָא", "כָּל", "אֶחָד", "וְאֶחָד", "רָאוּי", "לְיּיַּבֵּם.", "מַה", "דָמֵי", "לָהּ.", "קִידֵּשׁ", "אִשָּׁה", "מֲעַכְשָׁיו", "לְאַחַר", "שְׁנֵים", "עָשָׂר", "חוֹדֶשׁ", "וְשָׁלֵם", "הַזְּמָן", "בַּמִּלְחָמָה", "חוֹזֵר", "וּבָא", "לוֹ."]
def context8s6p2 : List String := ["הלכה:", "אֲשֶׁר", "אֵרַשׂ", "אִשָּׁה.", "אֵין", "לִי", "אֶלָּא", "רוֹבֶה", "שֶׁנָּשָא", "רֵיבָה.", "מְנַיִין", "רוֹבֶה", "שֶׁנָּשָׂא", "אַלְמָנָה.", "אַלְמוֹן", "שֶׁנָּשָׂא", "רֵיבָה.", "[אַלְמוֹן", "שֶׁנָּשָׂא", "אַלְמָנָה]", "מְנַיִין.", "תַּלְמוּד", "לוֹמַר", "אִשָּׁה.", "מִכָּל", "מָקוֹם.", "מַה", "תַלְמוּד", "לוֹמַר", "חֲדָשָׁה.", "פְּרָט", "לַמַּחֲזִיר", "אֶת", "גְּרוּשָׁתוֹ.", "אָמַר", "רִבִּי", "יוֹסֵי.", "זֹאת", "אוֹמָרָת", "הַנּוֹשֵׂא", "אֶת", "הָאַיְילוֹנִית", "הוֹאִיל", "וְאֵין", "מִצְוָה", "לֵישֵׁב", "עִמָּהּ", "אֵינוֹ", "חוֹזֵר."]
def context8s6p1 : List String := ["משנה:", "וּמִי", "הָאִישׁ", "אֲשֶׁר", "אֵירַשׂ", "אִשָּׁה", "וְלֹא", "לְקָחָהּ", "וְגוֹמֵר.", "אֶחָד", "הַמְאָרֵשׂ", "בְּתוּלָה", "וְאֶחָד", "הַמְאָרֵשׂ", "אֶת", "הָאַלְמָנָה", "אֲפִילוּ", "שׁוֹמֶרֶת", "יָבָם", "וַאֲפִילוּ", "שָׁמַע", "שֶׁמֵּת", "אָחִיו", "בַּמִּלְחָמָה", "חוֹזֶר", "וּבָא", "לוֹ.", "כָּל", "אֵילּוּ", "שׁוֹמְעִין", "דִּבְרֵי", "כֹהֵן", "מֵעֶרְכֵי", "מִלְחָמָה", "וְחוֹזְרִין", "וּמְסַפְּקִין", "מַיִם", "וּמָזוֹן", "וּמְתַקְּנִין", "אֶת", "הַדְּרָכִים."]


def candidates (brothers : Nat) (eachEligible : Bool) := if eachEligible then brothers else 0
abbrev matures (start finish : Nat) := start < 12 ∧ 12 ≤ finish

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-zevida» then decide ((context8s6p2.drop 34).take 3 = ["אָמַר", "רִבִּי", "יוֹסֵי."]) else
  false

theorem oneAndFive (n : Nat) :
    ((context8s6p1.drop 16).take 3 = ["אֲפִילוּ", "שׁוֹמֶרֶת", "יָבָם"] ∧
     (words.drop 0).take 5 = ["אֲפִילוּ", "שׁוֹמֶרֶת", "יָבָם", "לַחֲמִשָּׁה", "אַחִים."] ∧
     (words.drop 11).take 15 = ["תַּמָּן", "אֵין", "כָּל", "אֶחָד", "וְאֶחָד", "רָאוּי", "לֵישֵׁב", "בּוֹ.", "בְּרַם", "הָכָא", "כָּל", "אֶחָד", "וְאֶחָד", "רָאוּי", "לְיּיַּבֵּם."]) ∧
    (candidates n true - candidates n false = n ∧ candidates 5 true = 5) := by
  refine ⟨by decide, ?_⟩
  simp [candidates]

theorem twelfthMonth (s f : Nat) :
    (inPassage «rabbi-yose-b-zevida» = true ∧
     (context8s6p2.drop 30).take 4 = ["פְּרָט", "לַמַּחֲזִיר", "אֶת", "גְּרוּשָׁתוֹ."] ∧
     (words.drop 29).take 13 = ["קִידֵּשׁ", "אִשָּׁה", "מֲעַכְשָׁיו", "לְאַחַר", "שְׁנֵים", "עָשָׂר", "חוֹדֶשׁ", "וְשָׁלֵם", "הַזְּמָן", "בַּמִּלְחָמָה", "חוֹזֵר", "וּבָא", "לוֹ."]) ∧
    (s < 12 → (matures s (f+1) ∧ ¬matures s f ↔ f = 11)) := by
  refine ⟨by decide, ?_⟩
  unfold matures
  omega

end Talmud.FiveBrothersAndAnElapsedTerm
