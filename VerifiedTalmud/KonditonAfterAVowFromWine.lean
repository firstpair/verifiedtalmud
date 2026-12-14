import VerifiedTalmud.Catalog
/-! 6:9:2–3. The first flag marks a product still called by the name of its source, the second a mixture made mostly of the forbidden food. Rabbi Yose of the Mishnah holds that spiced wine is not called wine, so it is permitted unless it is mostly wine. Only when most of the soup is groats: there the majority decides, elsewhere the taste. -/
namespace Talmud.KonditonAfterAVowFromWine
open Catalog

def paragraph2 : List String := ["הלכה:", "מַה", "טַעֲמָא", "דְּרִבִּי", "יוֹסֵי.", "שֵׁם", "אָבִיו", "קָרוּי", "עָלָיו.", "עַל", "דַּעְתֵּיהּ", "דְּרִבִּי", "יוֹסֵי", "הַנּוֹדֵר", "מִן", "הַיַּיִן", "מוּתָּר", "בְּקוֹנְדִּיטוֹן."]
def paragraph3 : List String := ["מִן", "הַכְּרוּב", "אָסוּר", "בְּאִיסְפָּרָגוֹס", "כול׳.", "מִן", "הַגְּרִיסִין", "אָסוּר", "בַּמִּקְפָּה.", "וְהוּא", "שֶׁיְּהֵא", "רוּבָּן", "גְּרִיסִין.", "מִן", "הַמִּקְפָּה", "אָסוּר", "בַּשּׁוּם.", "וְהוּא", "שֶׁיְּהֵא", "רוּבָּן", "שׁוּם.", "וְהָכָא", "אַתְּ", "מְהַלֵּךְ", "אַחַר", "הַטַּעַם", "וָכָא", "אַתְּ", "מְהַלֵּךְ", "אַחַר", "הָרוֹב."]

def words : List String := paragraph2 ++ paragraph3
abbrev forbiddenDerivative (nameCarriedOver mostlyOfIt : Bool) := nameCarriedOver || mostlyOfIt

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 11).take 2 = ["דְּרִבִּי", "יוֹסֵי"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 5).take 4 = ["שֵׁם", "אָבִיו", "קָרוּי", "עָלָיו."]) ∧
    (forbiddenDerivative false false = false ∧ forbiddenDerivative true m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (n : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 27).take 4 = ["וְהוּא", "שֶׁיְּהֵא", "רוּבָּן", "גְּרִיסִין."]) ∧
    (forbiddenDerivative n true = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.KonditonAfterAVowFromWine
