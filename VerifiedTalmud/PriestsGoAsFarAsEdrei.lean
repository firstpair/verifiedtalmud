import VerifiedTalmud.Catalog
/-! 6:1:15. The first flag says Cohanim customarily go there, the second that the place lies beyond the stated limit. Custom shows the place counts as the Land. ווא is the Galilean spelling of Abba (the catalog entry lists בר װא); Eviatar of Dirma is taken to be the catalog’s Eviatar from Dama, as the English has it; Onias of Barat Ḥauran is the catalog’s Rebbi Onias from Hauran. Up to Edrei, and on the Bostra strip up to the orchard: they may go where custom reaches and not beyond it. -/
namespace Talmud.PriestsGoAsFarAsEdrei
open Catalog

def words : List String := ["רִבִּי", "זְעִירָא", "אֲזַל", "לְחַמְּתָא", "דִפְחָל", "וַהֲוָה", "חָמִי", "גַרְמֵיהּ", "יְהִיב", "לְבַר", "(מִן)", "מִדִּיקְלַיָּא", "דְּבָבֶל", "שָׁלַח", "שָׁאַל", "לְרִבִּי", "חִיָיא", "בַּר", "וָוא", "שָׁאַל", "רִבִּי", "חִיָיא", "בַּר", "וָוא", "לִתְרֵין", "בְּנוֹי", "דְּרִבִּי", "אֶבְיָתָר", "דְּירָמָה", "אָמְרִין", "לֵיהּ", "נְהִיגִין", "כֹּהֲנַיּיָא", "מָטֵיי", "עַד", "תַּמָּן.", "כָּהֲנַיָיא", "שְׁאָלוּן", "לְרִבִּי", "יוֹחָנָן", "הָהֵן", "חוּטָּא", "דְנָוֶה.", "אָמַר", "לוֹן", "רִבִּי", "יוֹחָנָן", "בְּשֵׁם", "רִבִּי", "חוּנְיָא", "דִבְרַת", "חַוְורָן.", "נְהִיגִין", "כֹּהֲנַיָא", "מָטֵיי", "עַד", "דְּרֵיי", "וְהָהֵן", "חוּטָּא", "דְבוֹצְרַיָיה", "עַד", "דְּפַרְדֵיסָא."]

abbrev permittedForCohen (customary beyondLimit : Bool) : Bool := customary && !beyondLimit

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 0).take 2 = ["רִבִּי", "זְעִירָא"]) else
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 20).take 4 = ["רִבִּי", "חִיָיא", "בַּר", "וָוא"]) else
  if p = «rebbi-eviatar-from-dama» then decide ((words.drop 26).take 3 = ["דְּרִבִּי", "אֶבְיָתָר", "דְּירָמָה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 38).take 2 = ["לְרִבִּי", "יוֹחָנָן"]) else
  if p = «rebbi-onias-from-hauran» then decide ((words.drop 48).take 4 = ["רִבִּי", "חוּנְיָא", "דִבְרַת", "חַוְורָן."]) else
  false

theorem textualCase  :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rebbi-eviatar-from-dama» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rebbi-onias-from-hauran» = true ∧
     (words.drop 31).take 5 = ["נְהִיגִין", "כֹּהֲנַיּיָא", "מָטֵיי", "עַד", "תַּמָּן."]) ∧
    (permittedForCohen true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rebbi-eviatar-from-dama» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rebbi-onias-from-hauran» = true ∧
     (words.drop 55).take 7 = ["עַד", "דְּרֵיי", "וְהָהֵן", "חוּטָּא", "דְבוֹצְרַיָיה", "עַד", "דְּפַרְדֵיסָא."]) ∧
    (permittedForCohen a b = true ↔ (a = true ∧ b = false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.PriestsGoAsFarAsEdrei
