import VerifiedTalmud.Catalog
/-! 9:2:1–2. The flags mark an excepted man and that she could otherwise marry him. Excluding men with whom no betrothal can take effect leaves the bill valid. The same flags. The Torah calls it severance only when what is excepted is a forbidden relation where marriage can take effect, so excluding a man she could marry spoils the bill. -/
namespace Talmud.PermittedToAllExceptForbiddenRelations
open Catalog

def paragraph1 : List String := ["משנה:", "הֲרֵי", "אַתְּ", "מוּתֶּרֶת", "לְכָל", "אָדָם", "אֶלָּא", "לְאַבָּא", "וּלְאָבִיךְ", "לְאָחִי", "וּלְאָחִיךְ", "לָעֶבֶד", "לְנָכְרִי", "וּלְכָל", "מִי", "שֶׁאֵין", "לָהּ", "קִידּוּשִׁין", "עָלָיו", "כָּשֵׁר.", "הֲרֵי", "אַתְּ", "מוּתֶּרֶת", "לְכָל", "אָדָם", "אֶלָּא", "אַלְמָנָה", "לְכֹהֵן", "גָּדוֹל", "גְּרוּשָׁה", "וַחֲלוּצָה", "לְכֹהֶן", "הֶדְיוֹט", "מַמְזֶרֶת", "וּנְתִינָה", "לְיִשְׂרָאֵל", "בַּת", "יִשְׂרָאֵל", "לְנָתִין", "וּלְמַמְזֵר", "וּלְכָל", "מִי", "שֶׁיֵּשׁ", "לָהּ", "עָלָיו", "קִידּוּשִׁין", "אֲפִילוּ", "בַעֲבֵירָה", "פָּסוּל.", "גּוּפוֹ", "שֶׁלַּגֵּט", "הֲרֵי", "אַתְּ", "מוּתֶּרֶת", "לְכָל", "אָדָם.", "רִבִּי", "יְהוּדָה", "אוֹמֵר", "וְדֵן", "דְּיִהְוֵי", "לִיכִי", "מִינַּאי", "סֵפֶר", "תֵּירוּכִין", "וְאִגֶּרֶת", "שִׁיבּוּקִין", "לִמְהָךְ", "לְהִתְנָסְבָא", "לְכָל", "גְּבַר", "דְּתִצְבַּיִין.", "גּוּפוֹ", "שֶׁלַּגֵּט", "שִׁיחְרוּר.", "הֲרֵי", "אַתְּ", "בֶּן", "חוֹרִין", "הֲרֵי", "אַתְּ", "לְעַצְמָךְ."]
def paragraph2 : List String := ["הלכה:", "גּוּפוֹ", "שֶׁלַּגֵּט", "הֲרֵי", "אַתְּ", "מוּתֶּרֶת", "לְכָל", "אָדָם", "כול׳.", "רִבִּי", "אָחָא", "אָמַר.", "כְּרִיתוּת", "לֹא", "הִתְפִּיסָה", "הַתּוֹרָה", "שֵׁם", "כְּרִיתוּת", "אֶלּא", "עֶרְוָה", "שֶׁיֵּשׁ", "בָּהּ", "הֲוָיָיה."]

def words : List String := paragraph1 ++ paragraph2
abbrev validBill (excepted marriageable : Bool) := !(excepted && marriageable)

def inPassage (p : Person) : Bool :=
  if p = «rav-aha» then decide ((words.drop 91).take 3 = ["רִבִּי", "אָחָא", "אָמַר."]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rav-aha» = true ∧
     (words.drop 13).take 6 = ["וּלְכָל", "מִי", "שֶׁאֵין", "לָהּ", "קִידּוּשִׁין", "עָלָיו"]) ∧
    (validBill e false = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (m : Bool) :
    (inPassage «rav-aha» = true ∧
     (words.drop 101).take 3 = ["עֶרְוָה", "שֶׁיֵּשׁ", "בָּהּ"]) ∧
    (validBill true true = false ∧ validBill false m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.PermittedToAllExceptForbiddenRelations
