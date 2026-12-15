import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 5:1:17–18. The first flag marks the deputy waving the cloths, the second Ben Arza at his post. He struck the cymbal at the deputy’s signal. The first flag marks knowing a special melody, the second producing sounds with his thumb in his mouth. Hugdas ben Levi (catalog hugras-b-levi) knew an extra melody. Rebbi Aḥa, who says so, is left unnamed because the catalog’s rav-aha mixes the Babylonian Rav Aḥa with the Jerusalem Rebbi Aḥa. -/
namespace Talmud.HugdasThumbAndBenArzaCymbal
open Catalog

def paragraph17 : List String := ["בֶּן", "אַרְזָה", "עַל", "הַצִּלְצָל.", "כַּהִיא", "דְתַנִּינָן", "תַּמָּן.", "הֵנִיף", "הַסְּגָן", "בַּסּוּדָרִין", "וְהִקִּישׁ", "בֶּן", "אַרְזָא", "בַּצִּלְצָל."]
def paragraph18 : List String := ["הוּגְדַּס", "בֶּן", "לִֵוי", "עַל", "הַשִּׁיר.", "אָמַר", "רִבִּי", "אָחָא.", "נְעִימָה", "יְתֵירָה", "הָיָה", "יוֹדֵעַ.", "וְאָמְרוּ", "עָלָיו", "עַל", "הוּגְדַּס", "בֶּן", "לֵוִי", "שֶׁהָיָה", "מַנְעִים", "אֶת", "קוֹלוֹ", "בַזֶּמֶר.", "וּכְשֶׁהָיָה", "נוֹעֵץ", "גּוֹדְלוֹ", "לְתוֹךְ", "פִּיו", "הָיָה", "מוֹצִיא", "כַמָּה", "מִינֵי", "זֶמֶר", "והָיוּ", "אֶחָיו", "הַכֹּהֲנִים", "נִזְקָרִין", "לוֹ", "בַת", "רֹאשׁ."]

def words : List String := paragraph17 ++ paragraph18
abbrev cymbalPlayed (deputyWaved benArza : Bool) : Bool := deputyWaved && benArza
abbrev specialMelody (knewIt usedThumb : Bool) : Bool := knewIt || usedThumb

def inPassage (p : Person) : Bool :=
  if p = «ben-arza» then decide ((words.drop 11).take 2 = ["בֶּן", "אַרְזָא"]) else
  if p = «hugras-b-levi» then decide ((words.drop 14).take 3 = ["הוּגְדַּס", "בֶּן", "לִֵוי"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «ben-arza» = true ∧
     inPassage «hugras-b-levi» = true ∧
     (words.drop 7).take 7 = ["הֵנִיף", "הַסְּגָן", "בַּסּוּדָרִין", "וְהִקִּישׁ", "בֶּן", "אַרְזָא", "בַּצִּלְצָל."]) ∧
    (cymbalPlayed true b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (t : Bool) :
    (inPassage «ben-arza» = true ∧
     inPassage «hugras-b-levi» = true ∧
     (words.drop 22).take 4 = ["נְעִימָה", "יְתֵירָה", "הָיָה", "יוֹדֵעַ."]) ∧
    (specialMelody true t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.HugdasThumbAndBenArzaCymbal
