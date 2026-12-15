import VerifiedTalmud.Catalog
/-! 10:6:1–2. The first flag marks putting his head and most of his body where he drinks, the second drinking in his own domain. Across domains he may drink only with head and most of the body inside. The flags are as before. A camel whose head and most of its body are inside is fed inside, as the same rule applies. -/
namespace Talmud.HeadAndMostOfTheBodyAndTheCamel
open Catalog

def paragraph1 : List String := ["משנה:", "לֹא", "יַעֲמוֹד", "אָדָם", "בִּרְשׁוּת", "הַיָחִיד", "וְיִשְׁתֶּה", "בִרְשׁוּת", "הָרַבִּים.", "בִּרְשׁוּת", "הָרַבִּים", "וְיִשְׁתֶּה", "בִרְשׁוּת", "הַיָחִיד", "אֶלָּא", "אִם", "כֵּן", "הִכְנִיס", "רֹאשׁוֹ", "וְרוּבּוֹ", "לִמְקוֹם", "שֶׁהוּא", "שׁוֹתֶה", "וְכֵן", "בַּגַּת.", "קוֹלֵט", "אָדָם", "מִן", "הַמַּזְחֵילָה", "לְמַטָּה", "מֵעֲשָׂרָה", "טְפָחִים", "מִן", "הַצִּינּוֹר", "וּמִכָּל", "מָקוֹם", "שׁוֹתֶה:"]
def paragraph2 : List String := ["הלכה:", "פיס׳.", "נִיחָא", "בִּרְשׁוּת", "הַיָחִיד", "וְיִשְׁתֶּה", "בִרְשׁוּת", "הָרַבִּים.", "בִּרְשׁוּת", "הָרַבִּים", "וְיִשְׁתֶּה", "בִרְשׁוּת", "הַיָחִיד", "אֵין", "פִּיו", "לְמַעֲלָה", "מֵעֲשָׂרָה", "טְפָחִים.", "שַׁנְיָיא", "הִיא", "שֶׁמִּתְגַּלְגְּלִין", "וְיוֹרְדִין.", "תַּנֵּי.", "גָּמָל", "שְׁרֹאשׁוֹ", "וְרוּבּוֹ", "מִבִּפְנִים", "מַלְעִיטִין", "אוֹתוֹ", "מִבִּפְנִים.", "מִבַּחוּץ", "מַלְעִיטִין", "אוֹתוֹ", "מִבַּחוּץ.", "נִיחָא", "מִבִּפְנִים", "מַלְעִיטִין", "אוֹתוֹ", "מִבִּפְנִים.", "מִבַּחוּץ", "מַלְעִיטִין", "אוֹתוֹ", "מִבַּחוּץ", "אֵין", "פִּיו", "לְמַעֲלָה", "מֵעֲשָׂרָה", "טְפָחִים."]

def words : List String := paragraph1 ++ paragraph2
abbrev mayDrink (headAndMostInside sameDomain : Bool) : Bool := sameDomain || headAndMostInside

theorem textualCase (h : Bool) :
    ((words.drop 14).take 6 = ["אֶלָּא", "אִם", "כֵּן", "הִכְנִיס", "רֹאשׁוֹ", "וְרוּבּוֹ"]) ∧
    (mayDrink h false = h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (s : Bool) :
    ((words.drop 60).take 6 = ["גָּמָל", "שְׁרֹאשׁוֹ", "וְרוּבּוֹ", "מִבִּפְנִים", "מַלְעִיטִין", "אוֹתוֹ"]) ∧
    (mayDrink true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.HeadAndMostOfTheBodyAndTheCamel
