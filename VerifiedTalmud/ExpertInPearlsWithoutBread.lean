import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 3:3:20. The flags mark that lesser men than he were ordained and that he was ordained. The flags mark his expertise in pearls and his having a loaf to eat. -/
namespace Talmud.ExpertInPearlsWithoutBread
open Catalog

def words : List String := ["שִׁמְעוֹן", "בַּר", "וָוא", "הֲוָה", "בְּדַמַּסְקוֹס", "וְאִיתְמַנּוּן", "דְּקִיקִין", "מִינֵּיהּ", "וְהוּא", "לֹא", "אִיתְמַנֵּי.", "שִׁמְעוֹן", "בַּר", "וָוא", "הֲוָה", "בָּקִי", "בְּמַרְגָּלִיתָא", "בְּכָל", "מִילָּה", "וְלָא", "הֲוָה", "לֵיהּ", "עִיגּוּל", "מֵיכְלֵיהּ.", "וַהֲוָה", "רִבִּי", "יוֹחָנָן", "קָרֵי", "עֲלוֹי", "וְגַם", "לֹא", "לַחֲכָמִים", "לֶחֶם.", "אָמַר", "כָּל", "מִי", "שֶׁאֵינוֹ", "מַכִּיר", "מַעֲשָׂיו", "שֶׁלְאַבְרָהָם", "יַכִּיר", "מַעֲשֶׂה", "אֲבוֹתָיו", "שֶׁלְזֶה.", "שִׁמְעוֹן", "בַּר", "וָוא", "הֲוָה", "בְּדַמַּסְקוֹס", "וְשָׁלַח", "לֵיהּ", "רִבִּי", "אַבָּהוּ", "חָדָא", "אִיגְרָא", "וִיהַב", "מִן", "סִיבְתֵּיהּ", "בְּגַוָּהּ.", "בְּגִין", "אִילֵּין", "סִבְתָּא", "קוּם", "אֶתְהַלֵּךְ", "לְאַרְעָא", "דְּיִשְׂרָאֵל.", "מִי", "יִגְלֶה", "עָפָר", "מֵעֵינֶיךָ", "רִבִּי", "יוֹחָנָן.", "אַבָּהוּ", "רִיגְלוּתָיָה", "אִיתְמַנֵּי.", "שִׁמְעֹן", "דְּמַעֲפָרָיָא", "לָא", "אִיתְמַנֵּי."]

abbrev passedOver (lesserOrdained heOrdained : Bool) := lesserOrdained && !heOrdained
abbrev breadNotToTheWise (expert hasLoaf : Bool) := expert && !hasLoaf

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-abba» then decide ((words.drop 0).take 5 = ["שִׁמְעוֹן", "בַּר", "וָוא", "הֲוָה", "בְּדַמַּסְקוֹס"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 25).take 3 = ["רִבִּי", "יוֹחָנָן", "קָרֵי"]) else
  if p = «rabbi-abahu» then decide ((words.drop 51).take 3 = ["רִבִּי", "אַבָּהוּ", "חָדָא"]) else
  false


def participant (p : Person) : Bool :=
  if p = «abraham» then decide ((words.drop 39).take 1 = ["שֶׁלְאַבְרָהָם"]) else
  false

theorem textualCase (l h : Bool) :
    (participant «abraham» = true) ∧
    ((inPassage «rabbi-shimon-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 5).take 5 = ["וְאִיתְמַנּוּן", "דְּקִיקִין", "מִינֵּיהּ", "וְהוּא", "לֹא"]) ∧
    (passedOver l h = true ↔ (l = true ∧ h = false))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases l <;> cases h <;> decide

theorem consequence (e l : Bool) :
    (participant «abraham» = true) ∧
    ((inPassage «rabbi-shimon-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 15).take 8 = ["בָּקִי", "בְּמַרְגָּלִיתָא", "בְּכָל", "מִילָּה", "וְלָא", "הֲוָה", "לֵיהּ", "עִיגּוּל"]) ∧
    (breadNotToTheWise e l = true ↔ (e = true ∧ l = false))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases e <;> cases l <;> decide

end Talmud.ExpertInPearlsWithoutBread
