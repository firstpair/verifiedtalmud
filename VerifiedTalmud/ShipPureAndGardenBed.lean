import VerifiedTalmud.Catalog
/-! 9:2:1–2. Four kinds at the four sides and one in the middle give five. The first flag marks use at sea, the second use on land. The sack serves on both and is susceptible; a ship serves only at sea. -/
namespace Talmud.ShipPureAndGardenBed
open Catalog

def paragraph1 : List String := ["משנה:", "מִנַּיִין", "לַסְּפִינָה", "שֶׁהִיא", "טְהוֹרָה", "שֶׁנֶּאֱמַר", "דֶּרֶךְ", "אֳנִיָּה", "בְלֶב", "יָם.", "מִנַּיִין", "לַעֲרוּגָה", "שֶׁהִיא", "שִׁשָּׁה", "עַל", "שִׁשָּׁה", "טְפָחִים", "זוֹרְעִין", "בְּתוֹכָהּ", "חֲמִשָּׁה", "זֵרְעוֹנִים", "אַרְבַּע", "בְּאַרְבַּע", "רוּחוֹת", "עֲרוּגָה", "וְאַחַת", "בָּאֶמְצַע", "שֶׁנֶּאֱמַר", "כִּי", "כָאָרֶץ", "תּוֹצִיא", "צִמְחָהּ", "וּכְגַנָּה", "זֵרוּעֶיהָ", "תַצְמִיחַ.", "זַרְעָהּ", "תַצְמִיחַ", "לֹא", "נֶאֱמַר", "אֶלָּא", "זֵרוּעֶיהָ", "תַצְמִיחַ:"]
def paragraph2 : List String := ["הלכה:", "ב׳.", "וְלֹא", "מִן", "הַיָּם", "לָמַדְתָּ.", "מַה", "יָם", "טָהוֹר.", "אַף", "הַסְּפִינָה", "טְהוֹרָה.", "וְלֹא", "מִן", "הַשַּׁק", "לָמַדְתָּ.", "מַה", "הַשַּׂק", "מְשַׁמֵּשׁ", "בַּיָּם", "וּמְשַׁמֵּשׁ", "בַּיַּבָּשָׁה.", "סְפִינָה", "מְשַׁמֶּשֶׁת", "בַּיָּם", "וְאֵינָהּ", "מְשַׁמֶּשֶׁת", "בַּיַּבָּשָׁה.", "רַבָּנִן", "דְּקַיְסָרִין", "אָמְרֵי.", "זוֹ", "סְפִינָה", "שֶׁלְּחֶרֶשׂ.", "מַה", "הַשַּׂק", "אֵינוֹ", "מְלַמֵּד", "עַל", "כָּל", "הָאָמוּר", "בַּפָּרָשָׁה.", "יָצָא", "כְלֵי", "חֶרֶשׂ", "שֶׂאֵינוֹ", "כָתוּב", "בַּפָּרָשָׁה", "שֶׁיְּלַמֵּד", "עָלָיו", "הַשַּׂק."]

def words : List String := paragraph1 ++ paragraph2
abbrev seeds (sides middle : Nat) : Nat := sides + middle
abbrev canBeImpure (usedAtSea usedOnLand : Bool) : Bool := usedOnLand || !usedAtSea

theorem textualCase  :
    ((words.drop 21).take 6 = ["אַרְבַּע", "בְּאַרְבַּע", "רוּחוֹת", "עֲרוּגָה", "וְאַחַת", "בָּאֶמְצַע"]) ∧
    (seeds 4 1 = 5) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 58).take 6 = ["מַה", "הַשַּׂק", "מְשַׁמֵּשׁ", "בַּיָּם", "וּמְשַׁמֵּשׁ", "בַּיַּבָּשָׁה."]) ∧
    (canBeImpure true true = true ∧ canBeImpure true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ShipPureAndGardenBed
