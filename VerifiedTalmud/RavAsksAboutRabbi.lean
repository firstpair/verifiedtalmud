import VerifiedTalmud.Catalog
/-! 2:1:8. Record the questioner and the person addressed. Rabbi is the subject of the question. The answer describes his gesture of covering his face, and he is neither asking nor asked. -/
namespace Talmud.RavAsksAboutRabbi
open Catalog

def words : List String := ["רַב", "שָׁאֵיל", "לְרִבִּי", "חִיָיא", "רַבָּא", "וְלֵינָא", "חָמֵי", "לְרִבִּי", "מְקַבֵּל", "עָלָיו", "עוֹל", "מַלְכוּת", "שָׁמַיִם.", "אָמַר", "לֵיהּ", "כַּד", "תַּחֲמִינֵיהּ", "יָהֵיב", "יָדֵיהּ", "עַל", "אַפּוֹהִי", "הוּא", "מְקַבֵּל", "עָלָיו", "עוֹל", "מַלְכוּת", "שָׁמַיִם.", "אָמַר", "לֵיהּ", "וְאֵינוֹ", "צָרִיךְ", "לְהַזְכִּיר", "יְצִיאַת", "מִצְרַיִם.", "אָמַר", "לֵיהּ", "לֵית", "אֶיפְשַׁר", "דְּלָא", "יַטֵּי", "מִילָּה.", "רִבִּי", "טַבְיוֹמֵי", "שָׁאַל", "לְרִבִּי", "חִזְקִיָּה", "לֵית", "הֲדָה", "אָמְרָה", "שֶׁאֵין", "לָךְ", "צָרִיךְ", "כַּוָּונָה", "אֶלָּא", "פָּסוּק", "הָרִאשׁוֹן", "בִּלְבַד.", "אָמַר", "לֵיהּ", "אָדָא", "יְתַנֶּה", "עַד", "וְשִׁנַּנְתָּם."]

abbrev asked (p : Person) : Option Person := if p = «rav» then some «rabbi-chiyya» else none

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 2 = ["רַב", "שָׁאֵיל"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 2).take 3 = ["לְרִבִּי", "חִיָיא", "רַבָּא"]) else
  if p = «rabi» then decide ((words.drop 6).take 2 = ["חָמֵי", "לְרִבִּי"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 0).take 5 = ["רַב", "שָׁאֵיל", "לְרִבִּי", "חִיָיא", "רַבָּא"]) ∧
    (asked «rav» = some «rabbi-chiyya») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 15).take 12 = ["כַּד", "תַּחֲמִינֵיהּ", "יָהֵיב", "יָדֵיהּ", "עַל", "אַפּוֹהִי", "הוּא", "מְקַבֵּל", "עָלָיו", "עוֹל", "מַלְכוּת", "שָׁמַיִם."]) ∧
    (asked «rabbi-chiyya» = none ∧ asked «rav» ≠ some «rabi») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavAsksAboutRabbi
