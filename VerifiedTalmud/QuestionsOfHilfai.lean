import VerifiedTalmud.Catalog
/-! 2:1:9. The flags record incense and that the stated order is only the preferred way. The baraita speaks of the preferred way; he asks whether the order is indispensable. The flags record that they became impure and that he immersed them. -/
namespace Talmud.QuestionsOfHilfai
open Catalog

def words : List String := ["רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא", "אָמַר.", "חִילְפַיי", "שָׁאַל.", "קוֹמֶץ", "שֶׁנְּתָנוֹ", "עַל", "גַּבֵּי", "מַעֲרֶכֶת", "לַיְלָה", "מָה", "הֵן.", "רִבִּי", "יִרְמְיָה", "אָמַר.", "חִילְפַיי", "שָׁאַל.", "אֵימֳרִין", "שֶׁנְּתָנָן", "עַל", "גַּבֵּי", "מַעֲרֶכֶת", "לַיְלָה", "מָה", "הֵן.", "וְלָאו", "מַתְנִיתָה", "הִיא.", "אֵין", "לָךְ", "קוֹדֵם", "לְתָמִיד", "שֶׁלְשַׁחַר", "אֶלָּא", "קְטוֹרֶת", "בִּלְבַד.", "מַתְנִיתָה", "לְמִצְוָה.", "מַה", "צְרִיכָה", "לִיהּ", "לְעִיכּוּב.", "צִיץ", "מָהוּ", "שֶׁיְּרַצֶּה", "עַל", "טּוּמְאַת", "יָדַיִם.", "יָדַיִים", "מָהוּ", "שֶׁיִּפָּסְלוּ", "מִשֵּׁם", "יוֹצֵא.", "וְלָאו", "מַתְנִיתָה", "הִיא.", "קִידֵּשׁ", "יָדָיו", "וְרַגְלָיו", "וְנִיטְמוּ", "מַטְבִּילָן", "וְהֵן", "טְהוֹרוֹת.", "יָצָא", "לֹא", "נִפְסְלוּ", "מִשֵּׁם", "יוֹצֵא.", "וְאַתְיָא", "כְמָאן", "דְּאָמַר.", "אֵין", "הַלִּינָּה", "פוֹסֶלֶת", "בַּיָּדַיִם.", "מַה", "צְרִיכָה", "לֵיהּ.", "[בְּרַם", "הָכָא]", "כְמָאן", "דְּאָמַר.", "לִינָּה", "פוֹסֶלֶת", "בַּיָּדַיִם.", "יָדַיִם", "מָהוּ", "שֶׁיִּפָּסְלוּ", "מִשֵּׁם", "מְחוּסָּר", "זְמַן.", "וְלָאו", "מַתְנִיתָה", "הִיא.", "קִידֵּשׁ", "יָדָיו", "וְרַגְלָיו", "הַיּוֹם", "לַעֲבוֹדַת", "שֶׁלְמָחָר."]

abbrev validBeforeDailyOffering (isIncense orderOnlyPreferred : Bool) := isIncense || orderOnlyPreferred
abbrev handsFit (becameImpure immersed : Bool) := !becameImpure || immersed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yaakov-b-acha» then decide ((words.drop 0).take 4 = ["רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא"]) else
  if p = «rebbi-hilfai» then decide ((words.drop 5).take 2 = ["חִילְפַיי", "שָׁאַל."]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 15).take 3 = ["רִבִּי", "יִרְמְיָה", "אָמַר."]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rabbi-yaakov-b-acha» = true ∧
     inPassage «rebbi-hilfai» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 31).take 8 = ["אֵין", "לָךְ", "קוֹדֵם", "לְתָמִיד", "שֶׁלְשַׁחַר", "אֶלָּא", "קְטוֹרֶת", "בִּלְבַד."]) ∧
    (validBeforeDailyOffering false o = true ↔ o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (i : Bool) :
    (inPassage «rabbi-yaakov-b-acha» = true ∧
     inPassage «rebbi-hilfai» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 59).take 7 = ["קִידֵּשׁ", "יָדָיו", "וְרַגְלָיו", "וְנִיטְמוּ", "מַטְבִּילָן", "וְהֵן", "טְהוֹרוֹת."]) ∧
    (handsFit true i = true ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.QuestionsOfHilfai
