import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 3:1:2. In the discussion following the question to Rabbi Ḥiyya bar Abba, including passersby changes an appearance test only when locals lack grounds for suspicion and passersby have them. Under the broader hypothetical test variation in what outsiders believe matters precisely when there is no local concern. The passage sets outsiders aside. -/
namespace Talmud.PassersbyAndTheAppearanceObjection
open Catalog

def words : List String := ["הלכה:", "מֵאֵימָתַי", "מוֹצִיאִין", "כו׳.", "עַד", "שֶׁלֹּא", "פָּסְקוּ", "עוֹבְדֵי", "עֲבוֹדָה", "מַהוּ", "שֶׁיִּהְיֶה", "מוּתָּר", "לַעֲשׂוֹת", "אַשְׁפָּה", "עַל", "פֶּתַח", "חֲצֵירוֹ.", "סִילָנִי", "שָׁאַל", "לְרִבִּי", "חִיָיא", "בַּר", "בָּא", "וְאָסַר", "לֵיהּ.", "רִבִּי", "חֲנִינָא", "אָמַר", "שָׁרָא", "לֵיהּ", "וַהֲווֹן", "אָמְרִין", "דּוּ", "נְסַב", "מַעֲשֵׂר", "וְהוֹרֵי", "עַל", "גַּרְמֵיהּ", "לָצֵאת", "לְחוּץ", "לָאָרֶץ", "דְּלָא", "לְמֵיסב", "מַעֲשֵׂר.", "מֵעַתָּה", "אֲפִילוּ", "מִשֶּׁפָּסְקוּ", "עוֹבְדֵי", "עֲבוֹדָה", "יְהֵא", "אָסוּר", "מִפְּנֵי", "מַרְאִית", "הָעַיִן", "שֶׁלֹּא", "יְהוּ", "אוֹמְרִים", "לְתוֹךְ", "שְׂדֵה", "בֵית", "הַשַׁלְּחִין", "שֶׁלּוֹ", "הוּא", "מוֹצִיא.", "יוֹדְעִין", "הֵן", "בְנֵי", "עִירוֹ", "אִם", "יֵשׁ", "לֹו", "בֵּית", "הַשַּׁלְּחִין", "אִם", "אֵין", "לוֹ.", "אָמַר", "רִבִּי", "יוֹסֵי", "הָדָא", "אָמְרָה", "לֹא", "חָשׁוּ", "לְעוֹבְרִין", "וּלְשָׁבִין", "מִפְּנֵי", "מַרְאִית", "הָעַיִן."]

def extraConcern (locals strangers : Bool) := locals || strangers

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 19).take 4 = ["לְרִבִּי", "חִיָיא", "בַּר", "בָּא"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 25).take 3 = ["רִבִּי", "חֲנִינָא", "אָמַר"]) else
  false

theorem textualCase (l s : Bool) :
    (participant «rabbi-chanina-b-chama» = true) ∧
    ((inPassage «rabbi-chiyya-b-abba» = true ∧
     (words.drop 64).take 4 = ["יוֹדְעִין", "הֵן", "בְנֵי", "עִירוֹ"] ∧
     (words.drop 81).take 7 = ["לֹא", "חָשׁוּ", "לְעוֹבְרִין", "וּלְשָׁבִין", "מִפְּנֵי", "מַרְאִית", "הָעַיִן."]) ∧
    (extraConcern l s ≠ l ↔ l = false ∧ s = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases l <;> cases s <;> decide

theorem consequence (l : Bool) :
    (participant «rabbi-chanina-b-chama» = true) ∧
    ((inPassage «rabbi-chiyya-b-abba» = true ∧
     (words.drop 68).take 8 = ["אִם", "יֵשׁ", "לֹו", "בֵּית", "הַשַּׁלְּחִין", "אִם", "אֵין", "לוֹ."] ∧
     (words.drop 81).take 4 = ["לֹא", "חָשׁוּ", "לְעוֹבְרִין", "וּלְשָׁבִין"]) ∧
    (extraConcern l true ≠ extraConcern l false ↔ l = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.PassersbyAndTheAppearanceObjection
