import VerifiedTalmud.Catalog
/-! 7:5:4. The first flag says the grapes have grown to the size of a white bean, the second that they count as “produce of the vineyard” (Deut. 22:9). Only then are they sanctified. He reads it as “they are not sanctified” before that size, because the verse speaks of produce: grapes smaller than a white bean are not sanctified. -/
namespace Talmud.GrapesAtTheSizeOfAWhiteBean
open Catalog

def words : List String := ["וַעֲנָבִים", "מִשֶּׁיֵּעָשׂוּ", "כְּפוּל", "הַלָּבָן.", "אָמַר", "רִבִּי", "חֲנַנְיָה", "בְּרֵיהּ", "דְּרִבִּי", "הִלֵּל", "דִּכְתִיב", "וּתְבוּאַת", "הַכָּרֶם.", "כֵּינִי", "מַתְנִיתָא", "אֵינָן", "מִתְקַדְּשׁוֹת."]

abbrev sanctified (beanSize vineyardProduce : Bool) : Bool := beanSize && vineyardProduce

def inPassage (p : Person) : Bool :=
  if p = «rebbi-hananiah-b-rebbi-hillel» then decide ((words.drop 4).take 6 = ["אָמַר", "רִבִּי", "חֲנַנְיָה", "בְּרֵיהּ", "דְּרִבִּי", "הִלֵּל"]) else
  false

theorem textualCase (x : Bool) :
    (inPassage «rebbi-hananiah-b-rebbi-hillel» = true ∧
     (words.drop 0).take 4 = ["וַעֲנָבִים", "מִשֶּׁיֵּעָשׂוּ", "כְּפוּל", "הַלָּבָן."]) ∧
    (sanctified true true = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (v : Bool) :
    (inPassage «rebbi-hananiah-b-rebbi-hillel» = true ∧
     (words.drop 13).take 4 = ["כֵּינִי", "מַתְנִיתָא", "אֵינָן", "מִתְקַדְּשׁוֹת."]) ∧
    (sanctified false v = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.GrapesAtTheSizeOfAWhiteBean
