import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 4:4:1. Compare the source of the settlement lien with the current husband for other incidents of marriage. Keep the original document in effect. The flag selects the kind of question asked. Zeira transmits Hamnuna’s distinction. Yose invokes Ḥisda on the original terms of remarriage. Allow a new settlement only in the remarriage branch of this model. -/
namespace Talmud.TheFirstHusbandsProperty
open Catalog

def words : List String := ["משנה:", "כְּנָסָהּ", "הֲרֵי", "הִיא", "כְאִשְׁתּוֹ", "לְכָל", "דָּבָר", "וּבִלְבַד", "שֶׁתְּהֵא", "כְתוּבָּתָהּ", "עַל", "נִכְסֵי", "בַּעֲלָהּ", "הָרִאשׁוֹן."]
def context4s4p2 : List String := ["הלכה:", "כְּנָסָהּ", "הֲרֵי", "הִיא", "כְאִשְׁתּוֹ", "לְכָל", "דָּבָר", "כול׳.", "כֵּיצַד", "הוּא", "עוֹשֶׂה.", "כּוֹנֵס", "וּמְגָרֵשׁ", "וּמַחֲזִיר", "וְהִיא", "[שׁוֹבֶרֶת]", "לוֹ", "עַל", "כְּתוּבָּתָהּ.", "אָמַר", "רִבִּי", "יוֹסֵה.", "לִצְדָדִין", "הִיא", "מַתְנִיתָא.", "אוֹ", "[שׁוֹבֶרֶת]", "לוֹ", "עַל", "כְּתוּבָּתָהּ.", "רִבִּי", "זְעִירָא", "בְשֵׁם", "רַב", "הַמְנוּנָא.", "כְּנָסָהּ", "וְגֵירְשָׁהּ", "וְהֶחֱזִירָהּ.", "אִם", "חִידֵּשׁ", "לָהּ", "כְּתוּבָּה", "כְּתוּבָּתָהּ", "עַל", "נְכָסָיו.", "וְאִם", "לָאו", "כְּתוּבָּתָהּ", "עַל", "נִיכְסֵי", "בַּעֲלָהּ", "הָרִאשׁוֹן.", "רִבִּי", "יוֹסֵי", "אָמַר", "בְּשֵׁם", "רַב", "חִסְדָּא.", "מַתְנִיתָא", "אָמְרָה", "כֵן", "שֶׁהַמְגָרֵשׁ", "אֶת", "הָאִשָּׁה", "וְהֶחֱזִירָהּ.", "עַל", "מְנָת", "כְּתוּבָּה", "הָרִאשׁוֹנָה", "הֶחֱזִירָהּ.", "סוֹף", "עַד", "שֶׁיַּכְנִיס", "וִיגָרֵשׁ", "וְיַחֲזִיר.", "דְּרוּבָּא", "אָתָא", "מֵימָר", "לָךְ.", "אֲפִילוּ", "כְּנָסָהּ", "וְגֵירְשָׁהּ", "וְהֶחֱזִירָהּ.", "אִם", "חִידֵּשׁ", "לָהּ", "כְּתוּבָּה", "עַל", "נְכָסָיו.", "וְאִם", "לָאו", "כְּתוּבָּתָהּ", "עַל", "נִיכְסֵי", "בַּעֲלָהּ", "הָרִאשׁוֹן."]


inductive Estate where
  | first | current
  deriving DecidableEq
def lien (remarried renewed : Bool) : Estate :=
  if remarried && renewed then .current else .first
def source (property renewed : Bool) : Estate := if property then lien true renewed else .current

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((context4s4p2.drop 30).take 2 = ["רִבִּי", "זְעִירָא"]) else
  if p = «hamnuna-yev-ketubah» then decide ((context4s4p2.drop 32).take 3 = ["בְשֵׁם", "רַב", "הַמְנוּנָא."]) else
  if p = «yose-yev-ketubah» then decide ((context4s4p2.drop 52).take 3 = ["רִבִּי", "יוֹסֵי", "אָמַר"]) else
  if p = «rav-chisda» then decide ((context4s4p2.drop 55).take 3 = ["בְּשֵׁם", "רַב", "חִסְדָּא."]) else
  false

theorem exception (p : Bool) :
    ((words.drop 2).take 5 = ["הֲרֵי", "הִיא", "כְאִשְׁתּוֹ", "לְכָל", "דָּבָר"] ∧
     (words.drop 7).take 7 = ["וּבִלְבַד", "שֶׁתְּהֵא", "כְתוּבָּתָהּ", "עַל", "נִכְסֵי", "בַּעֲלָהּ", "הָרִאשׁוֹן."]) ∧
    (source p false ≠ .current ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem replacement (r t : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «hamnuna-yev-ketubah» = true ∧
     inPassage «yose-yev-ketubah» = true ∧
     inPassage «rav-chisda» = true ∧
     (context4s4p2.drop 38).take 7 = ["אִם", "חִידֵּשׁ", "לָהּ", "כְּתוּבָּה", "כְּתוּבָּתָהּ", "עַל", "נְכָסָיו."] ∧
     (context4s4p2.drop 65).take 5 = ["עַל", "מְנָת", "כְּתוּבָּה", "הָרִאשׁוֹנָה", "הֶחֱזִירָהּ."] ∧
     (words.drop 7).take 7 = ["וּבִלְבַד", "שֶׁתְּהֵא", "כְתוּבָּתָהּ", "עַל", "נִכְסֵי", "בַּעֲלָהּ", "הָרִאשׁוֹן."]) ∧
    ((lien r t ≠ .first ↔ r = true ∧ t = true) ∧ lien true false = lien false t) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases t <;> decide

end Talmud.TheFirstHusbandsProperty
