import VerifiedTalmud.Catalog
/-! 3:3:4. If Rabbi Yehuda accepts the reminder rationale, the disjunction explaining his exemption leaves only lack of effect in the case at issue. Comparing a rejection of the reminder with an objection based on efficacy distinguishes the two only in an effective case under this model. -/
namespace Talmud.YehudaPrecautionaryImmersion
open Catalog

def words : List String := ["תַּנֵּי.", "אְמַר", "רִבִּי", "יְהוּדָה.", "כָּל", "עַצְמָן", "לֹא", "הִתְקִינוּ", "טְבִילָה", "זֹו", "אֶלָּא", "מִפְּנֵי", "טְבִילַת", "סֶרֶךְ.", "שֶׁפְּעָמִים", "שֶׁאָדָם", "הוֹלֵךְ", "לִרְחוֹץ", "וְהוּא", "נִזְכָּר", "קֶרִי", "יָשָׁן", "שֶׁיֵּשׁ", "בְּיָדוֹ", "וְחוֹזֵר", "וּבָא", "לֹו.", "תַּמָּן", "תַּנִּינָן.", "הַמְשַׁמֶּשֶׁת", "שֶׁרָאָת", "נִדָּה", "צְרִיכִין", "טְבִילָה.", "רִבִּי", "יוּדָה", "פּוֹטֵר.", "מַה", "חָלַק", "רִבִּי", "יוּדָה.", "עַל", "טְבִילַת", "סֶרֶךְ.", "אוֹ", "מִשֵּׁם", "אֲפִילוּ", "טוֹבֵל", "מַהוּ", "מוֹעִיל.", "מַה", "נְפַק", "מִינָּהּ.", "רָאָה", "קֶרִי.", "אִין", "תֵּימַר.", "חָלוּק", "רִבִּי", "יוּדָה", "עַל", "טְבִילַת", "סֶרֶךְ.", "דְּבַר", "תּוֹרָה", "הוּא.", "אִין", "תֵּימַר.", "אֲפִילוּ", "טוֹבֵל", "מַהוּ", "מוֹעִיל.", "מוֹעִיל", "הוּא", "שֶׁהוּא", "טוֹבֵל.", "כְּהָדָא", "דְתַנֵּי.", "אְמַר", "רִבִּי", "יְהוּדָה.", "כָּל", "עַצְמָן", "לֹא", "הִתְקִינוּ", "טְבִילָה", "זוֹ", "אֶלָּא", "מִפְּנֵי", "טְבִילַת", "סֶרֶךְ.", "שֶׁפְּעָמִים", "שֶׁאָדָם", "הוֹלֵךְ", "לִרְחוֹץ", "וְהוּא", "נִזְכָּר", "קֶרִי", "יָשָׁן", "שֶׁבְּיָדוֹ", "וְחוֹזֵר", "וּבָא", "לוֹ.", "[הָדָא", "אָמְרָה]", "לֹא", "חָלַק", "רִבִּי", "יְהוּדָה", "עַל", "טְבִילַת", "סֶרֶךְ", "אֶלָּא", "מִשֵׁם", "אֲפִילוּ", "טוֹבֵל", "מַה", "הוּא", "מוֹעִיל."]

def explains (acceptsReminder effective : Bool) := !acceptsReminder || !effective

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 2).take 2 = ["רִבִּי", "יְהוּדָה."]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 4).take 10 = ["כָּל", "עַצְמָן", "לֹא", "הִתְקִינוּ", "טְבִילָה", "זֹו", "אֶלָּא", "מִפְּנֵי", "טְבִילַת", "סֶרֶךְ."] ∧
     (words.drop 105).take 14 = ["לֹא", "חָלַק", "רִבִּי", "יְהוּדָה", "עַל", "טְבִילַת", "סֶרֶךְ", "אֶלָּא", "מִשֵׁם", "אֲפִילוּ", "טוֹבֵל", "מַה", "הוּא", "מוֹעִיל."]) ∧
    (explains true e = true ↔ e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 37).take 7 = ["מַה", "חָלַק", "רִבִּי", "יוּדָה.", "עַל", "טְבִילַת", "סֶרֶךְ."] ∧
     (words.drop 44).take 6 = ["אוֹ", "מִשֵּׁם", "אֲפִילוּ", "טוֹבֵל", "מַהוּ", "מוֹעִיל."]) ∧
    (explains false e ≠ explains true e ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.YehudaPrecautionaryImmersion
