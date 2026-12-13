import VerifiedTalmud.Catalog
/-! 1:1:8. Rabbi Eliezer’s presumption of protection supplies what a test based solely on posting a guard would lack exactly before a guard is posted. Under the presumption used by Rabbi Yose ben Ḥalafta at Tzippori, varying actual guard service cannot change the result. Without the presumption it can. -/
namespace Talmud.EarlyFigsAndTheGuard
open Catalog

def words : List String := ["הַבְּכִרוֹת", "וְהַמְּסוּיָיפוֹת", "הֲרֵי", "אֵילּוּ", "פְּטוּרוֹת.", "וְאֵילּוּ", "הֵן", "הַבְּכִירוֹת", "עַד", "שֶׁלֹּא", "הוֹשִׁיב", "שׁוֹמֵר.", "וּבְשׁוֹמֵר", "הַדָּבָר", "תָּלוּי.", "אָמַר", "רִבִּי", "יוֹסֵי", "בְּשֶׁאֵין", "בָּהּ", "כְּדֵי", "טַפֵּילַת", "שׁוֹמֵר.", "אֵילּוּ", "הֵן", "הַמְּסוּיָיפוֹת", "מִשֶּׁיְּקַפְּלוּ", "הַמִּקְצוֹעוֹת.", "רִבִּי", "לְעַיי", "אָמַר", "מִשּׁוּם", "רִבִּי", "לִיעֶזֶר", "הַבְּכִירוֹת", "הֲרֵי", "אֵילּוּ", "חַיָיבוֹת", "מִפְּנֵי", "שֶׁהֵן", "בְּחֶזְקַת", "מִשְׁתַּמְּרוֹת.", "רִבִּי", "יוֹסֵי", "בֵּין", "חַלְפוּתָא", "אָמַר", "הַשִּׁיתִין", "שֶׁבְּצִיפֹּרִין", "הֲרֵי", "אֵילּוּ", "חַיָיבוֹת", "מִפְּנֵי", "שֶׁהֵן", "בְּחֶזְקַת", "מִשְׁתַּמְּרוֹת."]

def underGuard (guard presumed : Bool) := guard || presumed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 32).take 2 = ["רִבִּי", "לִיעֶזֶר"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 42).take 4 = ["רִבִּי", "יוֹסֵי", "בֵּין", "חַלְפוּתָא"]) else
  false

theorem textualCase (g p : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 8).take 4 = ["עַד", "שֶׁלֹּא", "הוֹשִׁיב", "שׁוֹמֵר."] ∧
     (words.drop 34).take 8 = ["הַבְּכִירוֹת", "הֲרֵי", "אֵילּוּ", "חַיָיבוֹת", "מִפְּנֵי", "שֶׁהֵן", "בְּחֶזְקַת", "מִשְׁתַּמְּרוֹת."]) ∧
    (underGuard g p ≠ g ↔ g = false ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases p <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 47).take 9 = ["הַשִּׁיתִין", "שֶׁבְּצִיפֹּרִין", "הֲרֵי", "אֵילּוּ", "חַיָיבוֹת", "מִפְּנֵי", "שֶׁהֵן", "בְּחֶזְקַת", "מִשְׁתַּמְּרוֹת."]) ∧
    (underGuard true p = underGuard false p ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.EarlyFigsAndTheGuard
