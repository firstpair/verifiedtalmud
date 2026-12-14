import VerifiedTalmud.Catalog
/-! 1:6:4. For an ordinary deceased only in the courtyard; for a famous deceased even in the market. The flags mark a famous deceased and work done in the market. When Rebbi Ḥananiah the colleague of the rabbis died, they made his coffin in the market: he is the famous case. The later dispute about hewn stones is that of Rebbi Jehudah (the Tanna of the mishna) and the rabbis. -/
namespace Talmud.CoffinInTheMarketForTheFamous
open Catalog

def words : List String := ["וְאָרוֹן", "עִם", "הַמֵּת", "בֶּחָצֵר.", "הָדָא", "דַתְּ", "אָמַר", "בְּמֶת", "שֶׁאֵינוֹ", "מְפוּרְסָם.", "אֲבָל", "בְּמֵת", "שֶׁהוּא", "מְפוּרְסָם", "עוֹשִׂין", "לוֹ", "אָרוֹן", "אֲפִילוּ", "בַשּׁוּק.", "כַּד", "דְּמָךְ", "רִבִּי", "חֲנַנְיָה", "חֲבֵרוֹן", "דְּרַבָּנִין", "עַבְדּוֹן", "לֵיהּ", "אָרוֹן", "בַּשּׁוּקָא.", "הַכֹּל", "מוֹדִין", "שֶׁלֹּא", "יִקּוֹץ", "לוֹ", "אֲרָזִים.", "וְדִכְוָותָהּ", "לֹא", "יַחְצוֹב", "לוֹ", "אֲבָנִים.", "הָיוּ", "חָצוּבוֹת.", "תַּפְלוּגְתָא", "דְרִבִּי", "יְהוּדָה", "וְרַבָּנִן."]

abbrev coffinAllowed (famous inMarket : Bool) : Bool := !inMarket || famous
abbrev famousCase (p : Person) : Bool := decide (p = «rebbi-hananiah-the-colleague-of-the-rabbis»)

def inPassage (p : Person) : Bool :=
  if p = «rebbi-hananiah-the-colleague-of-the-rabbis» then decide ((words.drop 21).take 4 = ["רִבִּי", "חֲנַנְיָה", "חֲבֵרוֹן", "דְּרַבָּנִין"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 43).take 2 = ["דְרִבִּי", "יְהוּדָה"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rebbi-hananiah-the-colleague-of-the-rabbis» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 10).take 9 = ["אֲבָל", "בְּמֵת", "שֶׁהוּא", "מְפוּרְסָם", "עוֹשִׂין", "לוֹ", "אָרוֹן", "אֲפִילוּ", "בַשּׁוּק."]) ∧
    (coffinAllowed true m = true ∧ coffinAllowed false true = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence  :
    (inPassage «rebbi-hananiah-the-colleague-of-the-rabbis» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 19).take 10 = ["כַּד", "דְּמָךְ", "רִבִּי", "חֲנַנְיָה", "חֲבֵרוֹן", "דְּרַבָּנִין", "עַבְדּוֹן", "לֵיהּ", "אָרוֹן", "בַּשּׁוּקָא."]) ∧
    (coffinAllowed (famousCase «rebbi-hananiah-the-colleague-of-the-rabbis») true = true ∧ famousCase «rabbi-yehudah-b-ilai» = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CoffinInTheMarketForTheFamous
