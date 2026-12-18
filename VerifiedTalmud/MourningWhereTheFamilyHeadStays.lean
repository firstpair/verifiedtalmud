import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 3:5:12. Rebbi Simon cites Joshua ben Levi on following the family head. Under the restrictive explanation reported by Jacob bar Aḥa from Assi, those here count from departure and those there from closure. When the head is at the destination, both groups count from closure of the grave. The model covers the two locations in the teaching. -/
namespace Talmud.MourningWhereTheFamilyHeadStays
open Catalog

def words : List String := ["הֲרֵי", "שֶׁמּוֹלִיכִין", "אוֹתוֹ", "מִמָּקוֹם", "לְמָקוֹם.", "כְּגוֹן", "אִילֵּין", "דְּקָבְרִין", "בְּבֵית", "שָׁרֵיי.", "אִית", "תַּנָּיֵי", "תַנֵּי.", "אֵילּוּ", "שֶׁכָּן", "מוֹנִין", "מִשֶּׁיָצָא", "הַמֵּת.", "וְאֵילּוּ", "שֶׁשָּׁם", "מוֹנִין", "מִשֶּׁיִיסָתֵם", "הַגּוֹלֵל.", "אִית", "תַּנָּיֵי", "תַנֵּי.", "אֵילּוּ", "וָאֵילּוּ", "מוֹנִין", "מִשֶּׁיִסָתֵם", "הַגּוֹלֵל.", "רִבִּי", "סִימוֹן", "בְּשֵׁם", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי.", "הַכֹּל", "הוֹלֵךְ", "אַחַר", "גְּדוֹל", "הַמִּשְׁפָּחָה.", "רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא", "בְשֵׁם", "רִבִּי", "אַסּי.", "לְחוֹמָרִין.", "מָהוּ", "חוֹמָרִין.", "אִם", "הָיָה", "גְדוֹל", "הַמִּשְׁפָּחָה", "כָּאן.", "אֵילּוּ", "שֶׁכָּאן", "מוֹנִין", "מִשֶּׁיָצָא", "הַמֵּת", "וְאֵילּוּ", "שֶׁשָּׁם", "מוֹנִין", "מִשֶּׁיִּסָתֵם", "הַגּוֹלֵל.", "אִם", "הָיָה", "גְדוֹל", "מִשְׁפָּחָה", "שָׁם.", "אֵילּוּ", "וָאֵילּוּ", "מוֹנִין", "מִשֶּׁיִסָתֵם", "הַגּוֹלֵל.", "כְּהָדָא.", "גַּמְלִיאֵל", "זֵוּגָא", "דָמְכַת", "אַחְתֵּיהּ.", "סְלַק", "הִילֵּל", "אַחֲוֵהּ", "עִימֵּיהּ.", "אָמַר", "לֵיהּ", "רִבִּי", "מָנָא.", "מִכֵּיוָן", "שֶׁאַתְּ", "גְּדוֹל", "הַמִּשְׁפָּחָה", "כַּד", "תְּהֵא", "סְלַק", "גַּב", "אָחוּךְ", "הֲוֵי", "שְׁלַף", "סַנְדָּלָךְ."]

abbrev fromClosure (headThere mournerThere : Bool) := headThere || mournerThere

def inPassage (p : Person) : Bool :=
  if p = «rabbi-simon» then decide ((words.drop 31).take 2 = ["רִבִּי", "סִימוֹן"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 34).take 4 = ["רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי."]) else
  if p = «rabbi-yaakov-b-acha» then decide ((words.drop 43).take 4 = ["רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא"]) else
  if p = «rabbi-assi» then decide ((words.drop 48).take 2 = ["רִבִּי", "אַסּי."]) else
  false


def participant (p : Person) : Bool :=
  if p = «gamliel-the-twin» then decide ((words.drop 79).take 2 = ["גַּמְלִיאֵל", "זֵוּגָא"]) else
  if p = «hillel-brother-of-gamliel-the-twin» then decide ((words.drop 84).take 2 = ["הִילֵּל", "אַחֲוֵהּ"]) else
  if p = «mana-mourning-count» then decide ((words.drop 89).take 2 = ["רִבִּי", "מָנָא."]) else
  false

theorem textualCase (m : Bool) :
    (participant «gamliel-the-twin» = true ∧
     participant «hillel-brother-of-gamliel-the-twin» = true ∧
     participant «mana-mourning-count» = true) ∧
    ((inPassage «rabbi-simon» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-yaakov-b-acha» = true ∧
     inPassage «rabbi-assi» = true ∧
     (words.drop 38).take 5 = ["הַכֹּל", "הוֹלֵךְ", "אַחַר", "גְּדוֹל", "הַמִּשְׁפָּחָה."] ∧
     (words.drop 53).take 5 = ["אִם", "הָיָה", "גְדוֹל", "הַמִּשְׁפָּחָה", "כָּאן."]) ∧
    (fromClosure false m = m)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m : Bool) :
    (participant «gamliel-the-twin» = true ∧
     participant «hillel-brother-of-gamliel-the-twin» = true ∧
     participant «mana-mourning-count» = true) ∧
    ((inPassage «rabbi-simon» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-yaakov-b-acha» = true ∧
     inPassage «rabbi-assi» = true ∧
     (words.drop 68).take 5 = ["אִם", "הָיָה", "גְדוֹל", "מִשְׁפָּחָה", "שָׁם."] ∧
     (words.drop 26).take 5 = ["אֵילּוּ", "וָאֵילּוּ", "מוֹנִין", "מִשֶּׁיִסָתֵם", "הַגּוֹלֵל."]) ∧
    (fromClosure true m = true ∧ (fromClosure m true = fromClosure m false ↔ m = true))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.MourningWhereTheFamilyHeadStays
