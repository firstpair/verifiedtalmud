import VerifiedTalmud.Catalog
/-! 2:3:3. Record the reliance stated here. Rabbi Yose, who reports the dispute, is not modeled because the plain name is shared. The model reads the teaching as releasing the rival by either act. -/
namespace Talmud.RivalAfterHalitzah
open Catalog

def words : List String := ["פְּשִׁיטָא", "הָדָא", "מִילְתָא.", "אִיסּוּר", "מִצְוָה", "וְאִיסּוּר", "קְדוּשָׁה", "חָלַץ", "נִפְטְרָה", "צָרָתָהּ.", "וּבָא", "עָלֶיהָ.", "רִבִּי", "יוֹסֵה", "אָמַר.", "אִיתְפַּלְּגוּן", "רִבִּי", "לָעְזָר", "וְרִבִּי", "יוֹחָנָן", "אָמַר.", "לֹא", "נִפְטְרָה", "צָרָתָהּ.", "רִבִּי", "שַׁמַּי", "מַחְלִף", "שְׁמוּעָה.", "מִסְתַּבְּרָא", "עַל", "דְּרִבִּי", "שַׁמַּי", "דִּבְכָל", "אָתָר", "רִבִּי", "לָעְזָר", "סָמַךְ", "לְרִבִּי", "חִיָיה", "רַבָּה.", "דְּתַנֵּי", "רִבִּי", "חִיָיה.", "אִיסּוּר", "מִצְוָה", "אִיסּוּר", "קְדוּשָׁה", "חָלַץ", "לָהּ", "וּבָא", "עָלֶיהָ", "נִפְטְרָה", "צָרָתָהּ."]

abbrev reliesOn (p : Person) : Option Person := if p = «rabbi-elazar-b-pedat» then some «rabbi-chiyya» else none
abbrev rivalFreed (halitzah intercourse : Bool) := halitzah || intercourse

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 17).take 2 = ["לָעְזָר", "וְרִבִּי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 19).take 2 = ["יוֹחָנָן", "אָמַר."]) else
  if p = «rebbi-shammai» then decide ((words.drop 25).take 2 = ["שַׁמַּי", "מַחְלִף"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 38).take 2 = ["חִיָיה", "רַבָּה."]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rebbi-shammai» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 34).take 6 = ["רִבִּי", "לָעְזָר", "סָמַךְ", "לְרִבִּי", "חִיָיה", "רַבָּה."]) ∧
    (reliesOn «rabbi-elazar-b-pedat» = some «rabbi-chiyya») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (h b : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rebbi-shammai» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 45).take 8 = ["אִיסּוּר", "קְדוּשָׁה", "חָלַץ", "לָהּ", "וּבָא", "עָלֶיהָ", "נִפְטְרָה", "צָרָתָהּ."]) ∧
    (rivalFreed h b = false ↔ h = false ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases b <;> decide

end Talmud.RivalAfterHalitzah
