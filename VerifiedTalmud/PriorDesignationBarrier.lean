import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Terumot 9:3:4. Rabbi Yoḥanan’s water and fruit cases distinguish treatment before designation from prior designation followed by rejection.
MODEL: Model the common timing rule using strict precedence at impurity and a completed remedial step. Treat simultaneous designation as outside the prior class.
-/
namespace Talmud.PriorDesignationBarrier
open Catalog

def test (v : Person) (r : Prop) (i t : Nat) := v=«rabbi-yochanan-b-napacha» ∧ (r ∧ ¬(t<i))

def attribution4 : List String := ["רִבִּי", "אַבָּהוּ", "בְשֵׁם", "רִבִּי", "יוֹחָנָן", "שִׁיתְלֵי", "תְרוּמָה", "שֶׁנִּטְמֵאת", "שְׁתָלָן", "וְעוֹשֶׂה", "אוֹתָן", "תְּרוּמָה.", "וְאִם", "הָיוּ", "תְרוּמָה", "מֵעִיקָּרָן", "כְּבַר", "נִדְחוּ.", "רִבִּי", "אַבָּהוּ", "בְשֵׁם", "רִבִּי", "יוֹחָנָן", "מַיִם", "שֶׁנִּיטְמְאוּ", "מַשִּׁיקָן", "וְעוֹשֶׂה", "אוֹתָן", "מֵי", "חָג", "וְאִם", "הָיוּ", "מֵי", "חָג", "מֵעִיקָּרָן", "כְּבַר", "נִדְחוּ.", "רִבִּי", "אַבָּהוּ", "בְשֵׁם", "רִבִּי", "יוֹחָנָן", "תְּאֵנִים", "וַעֲנָבִים", "שֶׁנִּיטְמְאוּ", "סוֹחְטָן", "וְעוֹשֶה", "אוֹתָן", "תְּרוּמָה.", "וְאִם", "הָיוּ", "תְרוּמָה", "מֵעִיקָּרָן", "כְּבַר", "נִדְחוּ.", "רִבִּי", "זְעִירָא", "רִבִּי", "יַסָּא", "בְשֵׁם", "רִבִּי", "לָעְזָר", "סוֹחְטָן", "עַד", "פָּחוֹת", "מִכְּזֵיתִים", "וְיֵינוֹ", "כָּשֵׁר", "אֲפִילוּ", "לִנְסָכִים.", "אָמְרִין", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "פְּלִיג.", "מַה", "בֵּין", "לְקוּלָּא", "בֵין", "לְחוּמְרָא.", "אִין", "תֵּימַר", "לְקוּלָּא", "נִיחָא.", "אִין", "תֵּימַר", "לְחוּמְרָא", "הָא", "תַנִּינָן", "עַד", "שֶיִּגּוֹם", "אֶת", "הָאוֹכָלִים."]

def participant (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((attribution4.drop 0).take 6 = ["רִבִּי", "אַבָּהוּ", "בְשֵׁם", "רִבִּי", "יוֹחָנָן", "שִׁיתְלֵי"]) else
  if p = «rav-zera» then decide ((attribution4.drop 55).take 2 = ["רִבִּי", "זְעִירָא"]) else
  if p = «rabbi-assi» then decide ((attribution4.drop 57).take 2 = ["רִבִּי", "יַסָּא"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((attribution4.drop 60).take 2 = ["רִבִּי", "לָעְזָר"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((attribution4.drop 71).take 4 = ["רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ"]) else
  false

theorem criterion (i t k : Nat) (h : test «rabbi-yochanan-b-napacha» True i t) :
    (participant «rabbi-abahu» = true ∧
     participant «rav-zera» = true ∧
     participant «rabbi-assi» = true ∧
     participant «rabbi-elazar-b-pedat» = true ∧
     participant «rabbi-shimon-b-lakish» = true) ∧
    (¬test «rabbi-yochanan-b-napacha» True (i+k) t ↔ t-i<k) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (i t k : Nat) (_h : ¬test «rabbi-yochanan-b-napacha» True i t) :
    (participant «rabbi-abahu» = true ∧
     participant «rav-zera» = true ∧
     participant «rabbi-assi» = true ∧
     participant «rabbi-elazar-b-pedat» = true ∧
     participant «rabbi-shimon-b-lakish» = true) ∧
    (test «rabbi-yochanan-b-napacha» True i (t+k) ↔ i-t≤k) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.PriorDesignationBarrier
