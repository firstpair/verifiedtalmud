import VerifiedTalmud.Catalog
/-! 2:6:3–4. The first flag says the candelabrum is composite, the second that the day is a holiday. The prohibition covers only a candelabrum assembled from parts; one of a single piece may be set up. The first flag says the bread is baked as thin cakes, the second that he bakes only what he needs. Thin cakes tire the baker, so he bakes only what is needed; Rebbi Aḥa finds the source in a verse. Rebbi Aḥa of the Jerusalem Talmud is the Amora listed under rav-aha. -/
namespace Talmud.CompositeCandelabrumOnTheHoliday
open Catalog

def paragraph3 : List String := ["וְאֵין", "זוֹקְפִין", "אֶת", "הַמְּנוֹרָה", "בְּיוֹם", "טוֹב.", "הָדָא", "דְאַתְּ", "אָמַר", "בִּמְנוֹרָה", "שֵׁל", "פְּרָקִים.", "אֲבָל", "בִּמְנוֹרָה", "שֶׁאֵינָהּ", "שֵׁל", "פְּרָקִים", "לֹא", "בְדָא.", "כְּהָדָא", "תַּלְמִידוֹי", "דְרִבִּי", "יוֹסֵי", "הֲווֹן", "יְתִיבִין.", "נָפְלָת", "מְנַרְתָּא", "קוֹמֵיהוֹן", "וַהֲוָה", "כָל", "חַד", "וָחַד", "שְׁמִיט", "גַּרְמֵיהּ", "וַעֲרַק."]
def paragraph4 : List String := ["אֵין", "אוֹפִין", "פִּיתָּן", "גְּרִיצוֹת", "אֶלָּא", "רְקִיקִין.", "מִתּוֹךְ", "שֶׁאַתְּ", "מְיַיגְעוֹ.", "אַף", "הוּא", "אֵינוֹ", "אוֹפֶה", "אֶלָּא", "צוֹרְכוֹ.", "רִבִּי", "אָחָא", "שָׁמַע", "לָהּ", "מִן", "הָדָא.", "וּמֶה", "חֳרִי", "הָאַף", "הַגָּדוֹל", "הַזֶּה.", "וְרַבָּנִן", "שָׁמְעִין", "לָהּ", "מִן", "הָדָא.", "וְהִנֵּה", "שְׁלֹשָׁה", "סַלֵּי", "חוֹרִי", "עַל", "רֹאשִׁי."]

def words : List String := paragraph3 ++ paragraph4
abbrev mayRaise (composite holiday : Bool) := !holiday || !composite
abbrev bakeAllowed (thinCakes onlyNeeded : Bool) := thinCakes && onlyNeeded

def inPassage (p : Person) : Bool :=
  if p = «rav-aha» then decide ((words.drop 50).take 5 = ["רִבִּי", "אָחָא", "שָׁמַע", "לָהּ", "מִן"]) else
  false

theorem textualCase (c h : Bool) :
    (inPassage «rav-aha» = true ∧
     (words.drop 6).take 5 = ["הָדָא", "דְאַתְּ", "אָמַר", "בִּמְנוֹרָה", "שֵׁל"]) ∧
    (mayRaise c h = false ↔ c = true ∧ h = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases h <;> decide

theorem consequence (t n : Bool) :
    (inPassage «rav-aha» = true ∧
     (words.drop 35).take 5 = ["אֵין", "אוֹפִין", "פִּיתָּן", "גְּרִיצוֹת", "אֶלָּא"]) ∧
    (bakeAllowed t n = true ↔ t = true ∧ n = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases n <;> decide

end Talmud.CompositeCandelabrumOnTheHoliday
