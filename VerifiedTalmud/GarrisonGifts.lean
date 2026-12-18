import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.GarrisonGifts
open Catalog

/- SOURCE: Jerusalem Talmud Yoma 8:5:8.
MODELING: In Yose ben Simai's story reckon a sela as four dinars and count the commander's fifty separately. No obligation is inferred from the gifts. -/

def gifts (p : Person) (recipients : Nat) (total : Nat) := p=«yose-b-simai» ∧ total=4*recipients+50

def attribution8 : List String := ["תַּנֵּי.", "כָּל", "דָּבָר", "שֶׁהוּא", "שֶׁל", "סַכָּנָה", "אֵין", "אוֹמְרִין.", "יֵעָשׂוּ", "דְבָרִים", "בַּגּוֹיִם", "וּבִקְטַנִּים.", "אֶלָּא", "אֲפִילוּ", "בִּגְדוֹלִים", "בִּיִשְׂרָאֵל.", "מַעֲשֶׂהַ", "שֶׁנָּפְלָה", "דְלֵיקָה", "בַּחֲצַירוֹ", "שֶׁלְיוֹסֵי", "בֶּן", "סִימַאי", "בְּשִׁיחִין.", "וְיָרְדוּ", "בְנֵי", "קַצְרָה", "שֶׁלְצִיפּוֹרִין", "לְכַבּוֹתוֹ", "וְלֹא", "הִנִּיחַ", "לָהֶן.", "אָמַר.", "הַנִּיחוֹ", "לַגַּבַּאי", "שֶׁיִּגְבֶּה", "אֶת", "חוֹבוֹ.", "מִיַּד", "קָשַׁר", "עַלָיו", "הֶעָנָן", "וְכִיבָּהוּ.", "וּבְמוֹצָאֵי", "שַׁבָּת", "שָׁלַח", "לְכָל", "אֶחַד", "וְאֶחָד", "מֵהֶן", "סֶלַע.", "וּלְאִיפַּרְכוֹס", "שֶׁלָּהֶן", "חֲמִשִּׁים", "דֵּינָר.", "אָמְרוּ", "חֲכָמִים.", "לֹא", "הָיָה", "צָרִיךְ", "לַעֲשׂוֹת", "כֵּן.", "חַד", "נַפְּתַּיי", "הֲוָה", "מֵגִירֵיהּ", "דְּרִבִּי", "יוֹנָה.", "נָפְלַת", "דְלֵיקָתָא", "בִּמִגִירוּתֵיהּ", "דְּרִבִּי", "יוֹנָה.", "אֲזַל", "הַהוּא", "נַפְּתַּיָיא", "בְעֵי", "מִטְפַּתָּהּ.", "וְלָא", "שָׁבְקֵיהּ", "רִבִּי", "יוֹנָה.", "אֲמַר", "לֵיהּ.", "בַּגְרָךְ", "מִדְּלִי.", "אֲמַר", "לֵיהּ", "אִין.", "וְאִישְׁתְּזִיב", "כּוּלַּהּ.", "רִבִּי", "יוּדָן", "דִּכָפַר", "אִמִּי", "פָּרַס", "גּוּלְתֵּיהּ", "עַל", "גָּדִישָׁא", "דְנוּרָא.", "עָרְקָה", "מִינֵּיהּ."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yonah» then decide ((attribution8.drop 79).take 3 = ["שָׁבְקֵיהּ", "רִבִּי", "יוֹנָה."]) else
  if p = «yudan-of-kefar-ammi» then decide ((attribution8.drop 91).take 4 = ["רִבִּי", "יוּדָן", "דִּכָפַר", "אִמִּי"]) else
  false

theorem comparisonWithCommander (recipients : Nat) (total : Nat) : (participant «rabbi-yonah» = true ∧
     participant «yudan-of-kefar-ammi» = true) ∧
    (gifts «yose-b-simai» recipients total → (50<total-50 ↔ 13≤recipients)) := by
  refine ⟨by decide, ?_⟩
  unfold gifts at *
  grind

theorem inexactEquality (recipients : Nat) (total : Nat) : (participant «rabbi-yonah» = true ∧
     participant «yudan-of-kefar-ammi» = true) ∧
    (gifts «yose-b-simai» recipients total → total≠100) := by
  refine ⟨by decide, ?_⟩
  unfold gifts at *
  grind

end Talmud.GarrisonGifts
