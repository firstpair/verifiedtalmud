import VerifiedTalmud.Catalog
/-! 2:1:6. Follow the supplied translation identifying Nehorai ben Shania. A journey to testify is compatible with either a need for evidence or a wish to visit. His account supplies the visit to colleagues. This does not independently establish permission for a further degree of witnesses. -/
namespace Talmud.NehoraisJourneyToUsha
open Catalog

def words : List String := ["מַכִּירוֹ", "מַכִּירָיו", "מָהוּ", "לְחַלֵּל", "עָלֵיהֶן", "אֶת", "הַשַּׁבָּת.", "נִישְׁמְעִינָהּ", "מִן", "הָדָא.", "אָמַר", "[רִבִּי]", "נוֹהֲרַיי", "כָּאן", "שַׁנְיָיה.", "מַעֲשֶׂה", "שֶׁיָּרַדָתִּי", "לְהָעִיד", "עַל", "עֵד", "אֶחָד", "בְּאוּשָׁא.", "וְלֹא", "הָיוּ", "צְרִיכִין", "לִי", "אֶלָּא", "עִילָּה", "בִיקַּשְׁתִּי", "לְהַקְבִּיל", "פְּנֵי", "חֲבֵירַיי."]

abbrev motive413 (needed visit : Bool) := needed || visit

def inPassage (p : Person) : Bool :=
  if p = «nehorai-b-shania» then decide ((words.drop 12).take 1 = ["נוֹהֲרַיי"]) else
  false

theorem textualCase  :
    (inPassage «nehorai-b-shania» = true ∧
     (words.drop 15).take 7 = ["מַעֲשֶׂה", "שֶׁיָּרַדָתִּי", "לְהָעִיד", "עַל", "עֵד", "אֶחָד", "בְּאוּשָׁא."]) ∧
    (motive413 true false = motive413 false true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (v : Bool) :
    (inPassage «nehorai-b-shania» = true ∧
     (words.drop 22).take 10 = ["וְלֹא", "הָיוּ", "צְרִיכִין", "לִי", "אֶלָּא", "עִילָּה", "בִיקַּשְׁתִּי", "לְהַקְבִּיל", "פְּנֵי", "חֲבֵירַיי."]) ∧
    (motive413 false v = true ↔ v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.NehoraisJourneyToUsha
