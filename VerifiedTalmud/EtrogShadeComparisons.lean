import VerifiedTalmud.Catalog
/-! 3:6:4–5. The first flag marks a dark citron, the second one that grows that way in its land of origin. The discussion of shades continues with green. This theorem stays with the dark citron of the preceding line. -/
namespace Talmud.EtrogShadeComparisons
open Catalog

def paragraph4 : List String := ["אֶתְרוֹג", "הַכּוּשִׁי", "פָּסוּל.", "הַבָּא", "מִן", "הַכּוּשִׁי", "כָשֵׁר."]
def paragraph5 : List String := ["הַיָרוֹק", "כְּכַרְתָן.", "רִבִּי", "זְעוּרָה", "בְעָא", "קוֹמֵי", "רִבִּי", "אִימִּי.", "כָּהֵן", "כָּרְתִּינוֹן", "אוֹ", "דְדָמִי", "לָהֶן", "כָּרְתִּינוֹן.", "אֲמַר", "לֵיהּ.", "כָּהֵין", "כָּרְתִּינָן.", "אֵי", "זֶהוּ", "יְרַקְרַק", "שֶׁבִּירוֹקִים.", "רִבִּי", "לָעְזָר", "אוּמֵר.", "כְּשַׁעְוָה", "וּכְשׁוֹשַׁנַּת", "קַרְמָל.", "סוּמֲכוֹס", "אָמַר.", "כַּכַנְפֵי", "טַוָוס.", "אֵי", "זֶהוּ", "אֲדַמְדָּם", "שֶׁבָּאֲדוֹמֵים.", "זֶה", "זְהוֹרִית", "עֲמוּקָה.", "וָכָא", "הוּא", "אָמַר", "הָכֵין.", "אָמַר", "רִבִּי", "פִינְחָס.", "שַׁנְיָיא", "הִיא", "תַּמָּן", "דִּכְתִיב", "יְרַקְרַק."]

def words : List String := paragraph4 ++ paragraph5
abbrev valid (dark native : Bool) := !dark || native

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 10).take 1 = ["זְעוּרָה"]) else
  if p = «rabbi-ammi» then decide ((words.drop 14).take 1 = ["אִימִּי."]) else
  if p = «sumkhos» then decide ((words.drop 35).take 1 = ["סוּמֲכוֹס"]) else
  if p = «rabbi-pinchas» then decide ((words.drop 52).take 1 = ["פִינְחָס."]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-ammi» = true ∧
     inPassage «sumkhos» = true ∧
     inPassage «rabbi-pinchas» = true ∧
     (words.drop 0).take 7 = ["אֶתְרוֹג", "הַכּוּשִׁי", "פָּסוּל.", "הַבָּא", "מִן", "הַכּוּשִׁי", "כָשֵׁר."]) ∧
    (valid true n = true ↔ n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (d n : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-ammi» = true ∧
     inPassage «sumkhos» = true ∧
     inPassage «rabbi-pinchas» = true ∧
     (words.drop 7).take 2 = ["הַיָרוֹק", "כְּכַרְתָן."] ∧
     (words.drop 37).take 2 = ["כַּכַנְפֵי", "טַוָוס."]) ∧
    (valid d n = false ↔ d = true ∧ n = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases n <;> decide

end Talmud.EtrogShadeComparisons
