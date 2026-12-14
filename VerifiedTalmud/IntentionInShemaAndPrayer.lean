import VerifiedTalmud.Catalog
/-! 2:5:8–9. The flag records that they were handed to Rabbi Ḥizkiya, as the story tells. A true flag denotes the Shema and a false flag the prayer. The first position requires intention for neither. -/
namespace Talmud.IntentionInShemaAndPrayer
open Catalog

def paragraph8 : List String := ["רִבִּי", "חִזְקִיָּה", "וְרִבִּי", "יַעֲקֹב", "בַּר", "אָחָא", "הֲווּ", "יָתְבִין", "בְּחַד", "אֲתָר", "וַהֲוָה", "גַבֵּי", "רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא", "פְרִיטִין.", "אָתָת", "עֹנְתָא", "דִצְלוּתָא", "וְשָׁרְתוּן", "וִיהָבוּן", "לְרִבִּי", "חִזְקִיָּה.", "קָטַר", "פּוּרְתֵּיהּ", "לְפוּרְתֵּיהּ.", "וְשָרְתוּן", "וְעָרַק.", "אָמַר", "לֵיהּ", "וּמַה", "בְיָדְךָ."]
def paragraph9 : List String := ["אָמַר", "רִבִּי", "חֲנִינָא", "אַף", "מִי", "שֶׁהָיוּ", "מֵימָיו", "עַל", "כְּתֵיפוֹ", "הֲרֵי", "זֶה", "קוֹרֵא", "אֶת", "שְׁמַע", "וּמִתְפַּלֵּל.", "רַב", "חוּנָא", "אָמַר", "קִרְיַת", "שְׁמַע", "וּתְפִילָּה", "אֵינָן", "צְרִיכוֹת", "כַּוָונָה.", "אָמַר", "רִבִּי", "מָנָא", "קַשְׁיָיתָהּ", "קוֹמֵי", "רִבִּי", "פִינְחָס", "וַאֲפִילוּ", "תֵימַר", "קִרְיַת", "שְׁמַע", "צְרִיכָה", "כַּוָונָה", "תְפִילָּה", "אֵינָהּ", "צְרִיכָה", "כַוָונָה.", "אָמַר", "רִבִּי", "יוֹסֵי", "קִיַּימְתִּיהָ", "כִיַּי", "דָמַר", "רִבִי", "יַעֲקֹב", "בַּר", "אַחָא", "בְשֵׁם", "רִבִּי", "יוֹחָנָן", "הִגִּיעוּךָ", "סוֹף", "מְלֶאכֶת", "הַמַּיִם", "שֶׁאֵינָם", "מְחֻוָורִים", "דְּבַר", "תּוֹרָה."]

def words : List String := paragraph8 ++ paragraph9
abbrev held (handed : Bool) := handed
abbrev hunaNeeds (_shema : Bool) := false
abbrev manaNeeds (shema : Bool) := shema

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hizkiyah» then decide ((words.drop 1).take 1 = ["חִזְקִיָּה"]) else
  if p = «rabbi-yaakov-b-acha» then decide ((words.drop 3).take 3 = ["יַעֲקֹב", "בַּר", "אָחָא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 86).take 1 = ["יוֹחָנָן"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rabbi-hizkiyah» = true ∧
     inPassage «rabbi-yaakov-b-acha» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 21).take 3 = ["וִיהָבוּן", "לְרִבִּי", "חִזְקִיָּה."]) ∧
    (held g = true ↔ g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-hizkiyah» = true ∧
     inPassage «rabbi-yaakov-b-acha» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 51).take 6 = ["קִרְיַת", "שְׁמַע", "וּתְפִילָּה", "אֵינָן", "צְרִיכוֹת", "כַּוָונָה."] ∧
     (words.drop 66).take 8 = ["קִרְיַת", "שְׁמַע", "צְרִיכָה", "כַּוָונָה", "תְפִילָּה", "אֵינָהּ", "צְרִיכָה", "כַוָונָה."]) ∧
    (hunaNeeds s ≠ manaNeeds s ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.IntentionInShemaAndPrayer
