import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 3:2:12. Count half olives in separate eating intervals or threads in separate cloths. Assume no qualifying unit spans the two groups. Fix the same offense and offering category. Abun distinguishes the case of a change of offering. -/
namespace Talmud.MeasuresWithinOneLapseOfAwareness
open Catalog

def words : List String := ["רִבִּי", "יִצְחָק", "שָׁאַל.", "אַף", "בַּאֲכִילַת", "פְּרָסִים", "כֵּן.", "אָמַר", "רִבִּי", "יוֹסֵי.", "כָּל", "זֶה", "שְׁאִילְתָּה", "דְרִבִּי", "יִצְחָק", "לֵית", "הִיא", "כְלוּם.", "וכתיב", "בַּאֲכִילַת", "פְּרָסִים", "הַדָּבָר", "תָּלוּי.", "אִילּוּ", "אָכַל", "חֲצִי", "זַיִת", "בְּתוֹךְ", "כְּדֵי", "פְרַס", "זֶה", "וַחֲצִי", "זַיִת", "בְּתוֹךְ", "כְּדֵי", "פְרַס", "זֶה", "שֶׁמָּא", "כְלוּם", "הוּא.", "אָכַל", "כַּמָּה", "זֵיתִים", "וְכַמָּה", "פְרָסִים", "בְּהֶיעֱלֵם", "אֶחָד", "אֵינוֹ", "חַיָיב", "אֶלָּא", "אַחַת.", "רַבָּנִן", "דְּקַיְסָרִין", "אָמְרֵי.", "עַד", "דֵּין", "מְדַמֵּי", "לַהּ", "לַחֲלָבִים", "וּדְמִינָהּ", "לַשַּׁבָּת.", "אִילּוּ", "אָרַג", "חוט", "אֶחָד", "בְּתוֹךְ", "כְּדֵי", "בֶגֶד", "זֶה", "וְחוט", "אֶחָד", "בְּתוֹךְ", "כְּדֵי", "בֶגֶד", "זֶה", "שֶׁמָּא", "כְלוּם", "הוּא.", "אָרַג", "כַּמָּה", "חוּטִין", "בְּכַמָּה", "בְגָדִים", "בְּהֶיעֱלֵם", "אֶחָד", "אֵינוֹ", "חַיָיב", "אֶלָּא", "אַחַת.", "הֲרֵי", "בָּא", "חִיּוּב", "בְּקָרְבָּן", "בֵּנְתַיִים", "וְתֵימַר", "מִצְטָרְפִין.", "אָמַר", "רִבִּי", "אָבוּן.", "תַּמָּן", "חִייוּב", "בְקָרְבָּן.", "בְּרַם", "הָכָא", "קָרְבָּן."]

abbrev offerings (a b : Nat) : Nat := if 2 ≤ a ∨ 2 ≤ b then 1 else 0

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 0).take 2 = ["רִבִּי", "יִצְחָק"]) else
  if p = «rabbi-abun-jerusalem» then decide ((words.drop 97).take 2 = ["רִבִּי", "אָבוּן."]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 7).take 3 = ["אָמַר", "רִבִּי", "יוֹסֵי."]) else
  false

theorem textualCase  :
    (participant «rabbi-yose-b-zevida» = true) ∧
    ((inPassage «rabbi-yitzhak» = true ∧
     inPassage «rabbi-abun-jerusalem» = true ∧
     (words.drop 23).take 17 = ["אִילּוּ", "אָכַל", "חֲצִי", "זַיִת", "בְּתוֹךְ", "כְּדֵי", "פְרַס", "זֶה", "וַחֲצִי", "זַיִת", "בְּתוֹךְ", "כְּדֵי", "פְרַס", "זֶה", "שֶׁמָּא", "כְלוּם", "הוּא."] ∧
     (words.drop 61).take 17 = ["אִילּוּ", "אָרַג", "חוט", "אֶחָד", "בְּתוֹךְ", "כְּדֵי", "בֶגֶד", "זֶה", "וְחוט", "אֶחָד", "בְּתוֹךְ", "כְּדֵי", "בֶגֶד", "זֶה", "שֶׁמָּא", "כְלוּם", "הוּא."]) ∧
    (offerings 1 1 = 0 ∧ offerings 2 0 = 1)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Nat) :
    (participant «rabbi-yose-b-zevida» = true) ∧
    ((inPassage «rabbi-yitzhak» = true ∧
     inPassage «rabbi-abun-jerusalem» = true ∧
     (words.drop 78).take 11 = ["אָרַג", "כַּמָּה", "חוּטִין", "בְּכַמָּה", "בְגָדִים", "בְּהֶיעֱלֵם", "אֶחָד", "אֵינוֹ", "חַיָיב", "אֶלָּא", "אַחַת."] ∧
     (words.drop 96).take 9 = ["אָמַר", "רִבִּי", "אָבוּן.", "תַּמָּן", "חִייוּב", "בְקָרְבָּן.", "בְּרַם", "הָכָא", "קָרְבָּן."]) ∧
    (2 ≤ a → 2 ≤ b → offerings a b = 1)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold offerings; split <;> omega

end Talmud.MeasuresWithinOneLapseOfAwareness
