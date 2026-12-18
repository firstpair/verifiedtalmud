import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.TeachingPedigree
open Catalog
set_option autoImplicit false

def memory (p : Person) (a b : Nat) := p=«hillel» ∧ (a<b ∧ b≤a+14)

def attribution6 : List String := ["רִבִּי", "זְעִירָה", "בְשֵׁם", "רִבִּי", "אֶלְעָזָר.", "כָּל", "תּוֹרָה", "שֶׁאֵין", "לָהּ", "בֶיֵת", "אָב", "אֵינָהּ", "תּוֹרָה.", "תַּמָּן", "תַּנִּינָן.", "רָכַב", "עָלֶיהָ.", "נִשְׁעַן", "עָלֶיהָ.", "נִתְלָה", "בִזְנָבָהּ.", "עָבַר", "בָּהּ", "אֶת", "הַנָּהָר.", "קִיפֵּל", "עָלֶיהָ", "אֶת", "הַמּוֹסֵירָה.", "נָתַן", "טַלִּיתוֹ", "עָלֶיהָ.", "פְּסוּלָה.", "[אֲבָל", "קוֹשְׁרָהּ", "בַּמּוֹסֵרָה.", "עָשָׂה", "לָהּ", "סַנְדָּל", "בִּשְׁבִיל", "שֶׁלֹּא", "תַחֲלִיק.", "פֵּרַשׂ", "טַלִּיתוֹ", "עָלֶיהָ", "מִפְּנֵי", "הַזְּבוּבִין.", "כְּשֵׁרָה.", "זֶה", "הַכְּלָל.", "כֹּל", "שֶׁהוּא", "לְצָרְכָּהּ", "כְּשֵׁרָה.", "לְצוֹרֶךְ", "אַחֵר", "פְּסוּלָה.]", "הָדָא", "יַלְפַּה", "מִן", "הַהִיא", "וְהַהִיא", "יַלְפַּה", "מִן", "הָדָא.", "הָדָא", "יַלְפַּה", "מִן", "הַהִיא.", "שֶׁאִם", "תָּלָה", "בָהּ", "סַכִּין", "לְשׁוֹחֲטָהּ", "כְשֵׁרְה.", "וְהַהִיא", "יַלְפַּה", "מִן", "הָדָא.", "שֶׁכָּל", "עֲבוֹדָה", "שֶׁהִיא", "לְשֵׁם", "קֳדָשִׁים", "אֵינָהּ", "עֲבוֹדָה.", "וְיַתִּיר", "לָהֶן", "עַל", "יְדֵי", "חוֹלָה.", "אֶלָּא", "כְרִבִּי", "אִימִּי.", "וַאֲפִילוּ", "תֵימַר", "כְּרִבִּי", "סִימוֹן.", "כְּשֵׁם", "שֶׁנֶּעֶלְמָה", "זוֹ", "נֶעֶלְמָה", "זוֹ.", "אָמַר", "רִבִּי", "אָבוּן.", "וַהֲלֹא", "[אֵי]", "אֶיפְשַׁר", "לִשְׁנֵי", "שָׁבוּעוֹת", "שֶׁיָּחוּל", "אָרְבָּעָה", "עָשָׂר", "לִהְיוֹת", "בְּשַּׁבָּת.", "וְלָמָּה", "נִתְעַלְּמָה", "הֲלָכָה", "מֵהֶן.", "כְּדֵי", "לִיתֵּן", "גְּדוּלָּה", "לְהִלֵּל."]

def participant (p : Person) : Bool :=
  if p = «rav-zera» then decide ((attribution6.drop 0).take 2 = ["רִבִּי", "זְעִירָה"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((attribution6.drop 3).take 2 = ["רִבִּי", "אֶלְעָזָר."]) else
  if p = «rabbi-ammi» then decide ((attribution6.drop 92).take 2 = ["כְרִבִּי", "אִימִּי."]) else
  if p = «rabbi-simon» then decide ((attribution6.drop 96).take 2 = ["כְּרִבִּי", "סִימוֹן."]) else
  if p = «rabbi-avin-unspecified» then decide ((attribution6.drop 104).take 2 = ["רִבִּי", "אָבוּן."]) else
  false

theorem gap (a b : Nat) (x : memory «hillel» a b) : (participant «rav-zera» = true ∧
     participant «rabbi-elazar-b-pedat» = true ∧
     participant «rabbi-ammi» = true ∧
     participant «rabbi-simon» = true ∧
     participant «rabbi-avin-unspecified» = true) ∧
    (b-a≤14 ∧ (b-a=14 ↔ b=a+14)) := by
  refine ⟨by decide, ?_⟩
  unfold memory at *
  grind

theorem window (a b c : Nat) (x : memory «hillel» a b) (y : a≤c) (z : c<b) : (participant «rav-zera» = true ∧
     participant «rabbi-elazar-b-pedat» = true ∧
     participant «rabbi-ammi» = true ∧
     participant «rabbi-simon» = true ∧
     participant «rabbi-avin-unspecified» = true) ∧
    (0<b-c ∧ b≤c+14 ∧ (b=c+14 → c=a)) := by
  refine ⟨by decide, ?_⟩
  unfold memory at *
  grind

end Talmud.TeachingPedigree
