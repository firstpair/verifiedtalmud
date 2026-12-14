import VerifiedTalmud.Catalog
/-! 4:2:4. A true flag marks figs set apart for Shabbat. The explanation is given in the name of Rabbi Lazar son of Rabbi Yannai. The carrier answers that a Shabbat basket is not sold. -/
namespace Talmud.SabbathFigBasket
open Catalog

def words : List String := ["רִבִּי", "לָעְזָר", "בְּשֵׁם", "רִבִּי", "הוֹשַׁעְיָא", "בְּכַלְכָּלָה", "שֶׁל", "תְּאֵינִים", "הִיא", "מַתְנִיתָא.", "דְּבֵי", "רִבִּי", "יַנַּאי", "אָמְרֵי", "אֲפִילוּ", "נִצְרָה.", "רִבִּי", "לָעְזָר", "בֶּן", "אַנְטִיגֳנֹס", "בְּשֵׁם", "רִבִּי", "לָעְזָר", "בֵּירִבִּי", "יַנַּאי", "תִּיפְתָּר", "בִּתְאֵינָה", "הַמְיוּחֶדֶת", "לַשַּׁבָּת.", "דֵּלֹמָא", "רִבִּי", "חִיָיה", "רִבִּי", "אִימִּי", "רִבִּי", "אִיסִּי", "הֲווֹן", "יָתְבִין.", "עֲבַר", "חַד", "טְעִין", "כַּלְכָּלָה", "דִתְאֵינִים", "אֲמַר", "לֵיהּ", "לִיזְבוֹן", "אֲמַר", "לֵיהּ", "כַּלְכָּלַת", "שַׁבָּת", "אֵינָהּ", "מִזַּבְּנָה."]

abbrev forSale (sabbathBasket : Bool) := !sabbathBasket

def inPassage (p : Person) : Bool :=
  if p = «rabbi-oshaya» then decide ((words.drop 4).take 1 = ["הוֹשַׁעְיָא"]) else
  if p = «rebbi-eleazar-b-rebbi-yannai» then decide ((words.drop 22).take 3 = ["לָעְזָר", "בֵּירִבִּי", "יַנַּאי"]) else
  if p = «rabbi-ammi» then decide ((words.drop 33).take 1 = ["אִימִּי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-oshaya» = true ∧
     inPassage «rebbi-eleazar-b-rebbi-yannai» = true ∧
     inPassage «rabbi-ammi» = true ∧
     (words.drop 25).take 4 = ["תִּיפְתָּר", "בִּתְאֵינָה", "הַמְיוּחֶדֶת", "לַשַּׁבָּת."]) ∧
    (forSale s = false ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-oshaya» = true ∧
     inPassage «rebbi-eleazar-b-rebbi-yannai» = true ∧
     inPassage «rabbi-ammi» = true ∧
     (words.drop 48).take 4 = ["כַּלְכָּלַת", "שַׁבָּת", "אֵינָהּ", "מִזַּבְּנָה."]) ∧
    (forSale true = false ∧ (forSale s = true ↔ s = false)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SabbathFigBasket
