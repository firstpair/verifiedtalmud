import VerifiedTalmud.Catalog
/-! 1:1:19. For Rabbi Yose’s edible inner portion, a rule that invariably carries the outer exemption inward cannot give the reported combination. In the proposed model an exception is necessary. Modeling the answer reported by Rabbi Zeira and by Rabbi Ila in Rabbi Elazar’s name as a revocable outer exemption, the qualification affects the inner portion only if it is for food and the outer is exempt. -/
namespace Talmud.InnerFruitOuterFence
open Catalog

def words : List String := ["שׁוֹרֶשׁ", "פָּטוּר", "פּוֹטֵר.", "וְהָתַנִּינָן", "רִבִּי", "יוֹסֵי", "אוֹמֵר", "אֲפִילוּ", "הַפְּנִימִי", "לְמַאֲכָל", "וְהַחִיצוֹן", "לִסְיָיג", "הַפְּנִימִי", "חַיָיב", "וְהַחִיצוֹן", "פָּטוּר.", "וְיִפְטוֹר", "צַד", "הַחִיצוֹן", "לְצַד", "הַפְּנִימִי.", "רִבִּי", "זְעִירָא", "אָמַר", "לָהּ", "סְתָם", "רִבִּי", "לָא", "בְשֵׁם", "רִבִּי", "לָעְזָר", "רָאוּי", "הוּא", "לַחֲשׁוֹב", "עָלָיו", "לְחַיְיבוֹ."]

def exemptingRoot (food outerExempt canChange : Bool) := food && (!outerExempt || canChange)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 4).take 2 = ["רִבִּי", "יוֹסֵי"]) else
  if p = «rav-zera» then decide ((words.drop 21).take 2 = ["רִבִּי", "זְעִירָא"]) else
  if p = «rabbi-ila-jerusalem» then decide ((words.drop 26).take 2 = ["רִבִּי", "לָא"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 29).take 2 = ["רִבִּי", "לָעְזָר"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-ila-jerusalem» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 8).take 8 = ["הַפְּנִימִי", "לְמַאֲכָל", "וְהַחִיצוֹן", "לִסְיָיג", "הַפְּנִימִי", "חַיָיב", "וְהַחִיצוֹן", "פָּטוּר."] ∧
     (words.drop 16).take 5 = ["וְיִפְטוֹר", "צַד", "הַחִיצוֹן", "לְצַד", "הַפְּנִימִי."]) ∧
    ((exemptingRoot true true c = true ∧ exemptingRoot true true false = false) ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (f o : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-ila-jerusalem» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 0).take 3 = ["שׁוֹרֶשׁ", "פָּטוּר", "פּוֹטֵר."] ∧
     (words.drop 31).take 5 = ["רָאוּי", "הוּא", "לַחֲשׁוֹב", "עָלָיו", "לְחַיְיבוֹ."]) ∧
    (exemptingRoot f o true ≠ exemptingRoot f o false ↔ f = true ∧ o = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases o <;> decide

end Talmud.InnerFruitOuterFence
