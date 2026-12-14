import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 8:1:3. The first flag marks that an officer repeats the priest’s words to the people; the second that the speech is given in the battle array itself. In the battle array the priest speaks in the holy language; Rebbi Ḥaggai asks whether the officer should repeat it there too, and Rebbi Ḥiyya bar Ada objects from the order of the verses. -/
namespace Talmud.OfficerOrPriestFirstInBattleArray
open Catalog

def words : List String := ["לֹא", "מִסְתַּבְּרָא", "דְלֹא", "וּפָקְדוּ", "שָׂרֵי", "צְבָאוֹת", "בְּרֹאשׁ", "הָעָם.", "וְאַחַר", "כָּךְ", "וְנִגַּשׁ", "הַכֹּהֵן", "וְדִבֵּר", "אֶל", "הָעָם.", "מָאן", "דִּי", "מַתְקֵן", "לוֹן", "הוּא", "מַשְׁמַע", "לוֹן.", "אֵין", "מִקְרָא", "אָמוּר", "עַל", "סֵדֶר.", "בִּסְפָר", "אַתְּ", "אָמַר.", "שׁוֹטֵר", "שׁוֹמֵעַ", "מִפִּי", "כֹהֵן", "פָּרָשָׁה", "וְאוֹמְרָהּ", "לָעָם", "בְּכָל", "לָשׁוֹן.", "אֲבָל", "בְּעַרְכֵי", "הַמִּלְחָמָה", "מְסַפְּקִין", "מַיִם", "וּמָזוֹן", "וּמְתַקְּנִין", "אֶת", "הַדְּרָכִים.", "רִבִּי", "חַגַּיי", "בָּעֵי.", "כְּמָה", "דְתֵימַר", "בִּסְפָר.", "שׁוֹטֵר", "שׁוֹמֵעַ", "פָּרָשָׁה", "מִפִּי", "כֹהֵן", "וְאוֹמְרָה", "לָעָם", "בְּכָל", "לָשׁוֹן.", "וֶאֱמוֹר", "אַף", "בְּעַרְכֵי", "הַמִּלְחָמָה", "כֵן.", "הָתִיב", "רִבִּי", "חִיָיה", "בַּר", "אָדָא.", "לֹא", "מִסְתַּבְּרָא", "דְלֹא", "וְהָיָה", "כְּכַלּוֹת", "הַשּׁוֹטְרִים", "לְדַבֵּר", "אֶל", "הָעָם", "וְאַחַר", "כָּךְ", "וְנִגַּשׁ", "הַכֹּהֵן", "וְדִבֵּר", "אֶל", "הָעָם.", "אָמַר", "לֵיהּ.", "מִכֵּיוָן", "דְּאַתְּ", "אָמַר.", "אֵין", "מִקְרָא", "אָמוּר", "עַל", "הַסֵּדֶר.", "לֵית", "שְׁמַע", "מִינָהּ", "כְּלוּם."]

abbrev anyLanguage (officerRepeats battleArray : Bool) := officerRepeats && !battleArray

def inPassage (p : Person) : Bool :=
  if p = «rabbi-haggai» then decide ((words.drop 49).take 1 = ["חַגַּיי"]) else
  if p = «rebbi-hiyya-b-ada» then decide ((words.drop 70).take 3 = ["חִיָיה", "בַּר", "אָדָא."]) else
  false

theorem textualCase  :
    (inPassage «rabbi-haggai» = true ∧
     inPassage «rebbi-hiyya-b-ada» = true ∧
     (words.drop 30).take 8 = ["שׁוֹטֵר", "שׁוֹמֵעַ", "מִפִּי", "כֹהֵן", "פָּרָשָׁה", "וְאוֹמְרָהּ", "לָעָם", "בְּכָל"]) ∧
    (anyLanguage true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-haggai» = true ∧
     inPassage «rebbi-hiyya-b-ada» = true ∧
     (words.drop 63).take 4 = ["וֶאֱמוֹר", "אַף", "בְּעַרְכֵי", "הַמִּלְחָמָה"]) ∧
    (anyLanguage true true = false ∧ anyLanguage false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OfficerOrPriestFirstInBattleArray
