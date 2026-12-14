import VerifiedTalmud.Catalog
/-! 4:1:7. After the Sabbath no, until the seder ends yes; Monday and Thursday no, until the fast prayers end yes; the willow day no, from the afternoon prayer yes; the New Moon yes: four of seven. Not weaving from the beginning of Av is also legitimate usage, which makes five legitimate customs in the list. -/
namespace Talmud.WorkCustomsLegitimacyCount
open Catalog

def words : List String := ["כָּל", "הַדְּבָרִים", "תָּלוּ", "אוֹתָן", "בַּמֵּנְהָג.", "נַשְׁיָיא", "דִנְהִיגִין", "דְּלָא", "לְמֵיעֲבַד", "עוֹבְדָא", "בָאֲפוּקֵי", "שׁוּבְתָא", "אֵינוֹ", "[מִנְהָג].", "עַד", "יַפְנֵי", "סִדְרָא", "[מִנְהָג].", "בַּתְּרִיָיא", "וּבַחֲמִשְׁתָּא", "[אֵינוֹ", "מִנְהָ]ג.", "עַד", "יִתְפַּנֵּי", "תַעֲנִיתָא", "מִנְהָג.", "יוֹמָא", "דַעֲרוּבְתָא", "אֵינוֹ", "מִנְהָג.", "מִן", "מִנְחְתָא", "וּלְעֵיל", "מִנְהָג.", "יוֹמָא", "דְיַרְחָא", "מִנְהָג.", "אָמַר", "רִבִּי", "זְעוּרָה.", "נַשְׁיָיא", "דִנְהָגָן", "דְּלָא", "לְמִישְׁתַּיָיא", "מִן", "דְּאָב", "עֲלִיל", "מִנְהָג.", "שֶׁבּוֹ", "פָּסְקָה", "אֶבֶן", "שְׁתִיָיה.", "מַה", "טַעֲמָא.", "כִּי", "הַשָּׁתוֹת", "יֵהָרֵסוּן."]

abbrev customs : List Bool := [false, true, false, true, false, true, true]

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 38).take 2 = ["רִבִּי", "זְעוּרָה."]) else
  false

theorem textualCase  :
    (inPassage «rav-zera» = true ∧
     (words.drop 22).take 4 = ["עַד", "יִתְפַּנֵּי", "תַעֲנִיתָא", "מִנְהָג."]) ∧
    ((customs.filter id).length = 4 ∧ customs.length = 7) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-zera» = true ∧
     (words.drop 41).take 7 = ["דִנְהָגָן", "דְּלָא", "לְמִישְׁתַּיָיא", "מִן", "דְּאָב", "עֲלִיל", "מִנְהָג."]) ∧
    (((customs ++ [true]).filter id).length = 5) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WorkCustomsLegitimacyCount
