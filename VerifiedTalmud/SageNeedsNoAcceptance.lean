import VerifiedTalmud.Catalog
/-! 2:3:4. The flags record a sage seated in the academy and an acceptance made from the start, which Rabbi La requires. Rabbi Yose’s question about this condition is not modeled. The text links Rabbi La with Rabbi Shimon ben Lakish’s conduct at the house of Rabbi Yannai. -/
namespace Talmud.SageNeedsNoAcceptance
open Catalog

def words : List String := ["תַּנִּי", "כָּל", "הַבָּא", "צָרִיךְ", "לְקַבֵּל", "עָלָיו", "אֲפִילוּ", "חָבֵר", "אֲפִילוּ", "תַּלְמִיד", "חָכָם", "אֲבָל", "חָכָם", "שֶׁיָּשַׁב", "בִּישִׁיבָה", "אֵינוֹ", "צָרִיךְ", "לְקַבֵּל", "עָלָיו", "שֶׁכְּבָר", "קִיבֵּל", "עָלָיו", "מִשָּׁעָה", "שֶׁיָּשַׁב.", "אָמַר", "רִבִּי", "לָא", "וְהוּא", "שֶׁקִּיבֵּל", "עָלָיו", "מִשָּׁעָה", "רִאשׁוֹנָה.", "רִבִּי", "יוֹסֵי", "בְּעֵי", "אִי", "מִשָּׁעָה", "רִאשׁוֹנָה", "לָמָּה", "לִי", "חָבֵר", "אֲפִילוּ", "עַם", "הָאָרֶץ.", "אַתְיָא", "דְּרִבִּי", "לָא", "כְּרִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ.", "דְּרִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "הֲוָה", "סְלַק", "לְגַבֵּי", "אִילֵּין", "דְּבֵי", "רִבִּי", "יַנַּאי", "וַהֲווֹ", "נְשָׁיָיא", "חַזְיָין", "לֵיהּ", "וְעָרְקָן", "מִן", "קוֹמוֹי.", "אָמַר", "לוֹן", "אָבֹא", "לְכוֹן", "בַּיְיתָא", "עַם", "הָאָרֶץ", "אֲנִי", "אֶצֶל", "הָטָּהֳרוֹת."]

abbrev mustAccept (seatedSage acceptedBefore : Bool) := !(seatedSage && acceptedBefore)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ila-jerusalem» then decide ((words.drop 24).take 3 = ["אָמַר", "רִבִּי", "לָא"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 47).take 4 = ["כְּרִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ."]) else
  if p = «rabbi-yannai» then decide ((words.drop 61).take 1 = ["יַנַּאי"]) else
  false

theorem textualCase (s a : Bool) :
    (inPassage «rabbi-ila-jerusalem» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 11).take 8 = ["אֲבָל", "חָכָם", "שֶׁיָּשַׁב", "בִּישִׁיבָה", "אֵינוֹ", "צָרִיךְ", "לְקַבֵּל", "עָלָיו"]) ∧
    (mustAccept s a = false ↔ s = true ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases a <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-ila-jerusalem» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 27).take 5 = ["וְהוּא", "שֶׁקִּיבֵּל", "עָלָיו", "מִשָּׁעָה", "רִאשׁוֹנָה."]) ∧
    (mustAccept true false = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.SageNeedsNoAcceptance
