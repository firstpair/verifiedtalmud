import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.MinorityHeave
open Catalog

/- SOURCE: Jerusalem Talmud Terumot 4:7:5.
MODELING: Contrast Samuel's proposed majority restriction with the example in Yohanan's name of one seah in ninety-nine ordinary units. Scale both by the same positive measure. -/

def majority (p : Person) (sacred : Nat) (ordinary : Nat) := p=«shmuel-(amora)» ∧ ordinary<sacred

def exampleCase (p : Person) (sacred : Nat) (ordinary : Nat) (unit : Nat) := p=«rabbi-yochanan-b-napacha» ∧ 0<unit ∧ sacred=unit ∧ ordinary=99*unit

def attribution5 : List String := ["מִילַּתְהוֹן", "דְּרַבָּנִין", "פְלִיגָא.", "כַּהֲנָא", "שָׁאַל", "לִשְׁמוּאֵל", "לֹא", "מִסְתַּבְּרָא", "הָדֵין", "מְדוּמָּע", "דְּתַנִּינָן", "הָכָא", "שֶׁרוּבָּהּ", "תְּרוּמָה.", "אָמַר", "לֵיהּ", "וַאֲנָא", "סָבַר", "כֵּן", "אֶלָּא", "תְּסַלֵּק", "לְאַרְעָא", "דְיִשְׂרָאֵל", "אַתְּ", "שְׁאִיל", "לָהּ.", "כַּד", "סְלַק", "שְׁמַע", "הָדָא", "דָמַר", "רִבִּי", "יוֹסֵי", "בְשֵׁם", "רִבִּי", "יוֹחָנָן", "וַאֲפִילוּ", "סְאָה", "שֶׁנָּפְלָה", "לְתוֹךְ", "תִּשְׁעִים", "וְתֵשַׁע", "חוּלִין.", "אָמַר", "רִבִּי", "אַבָּהוּ", "כָּךְ", "מֵשִׁיב", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "אֶת", "רִבִּי", "יוֹחָנָן", "וְאוֹתָהּ", "סְאָה", "הִיא", "פוֹטֶרֶת", "אֶת", "הַכֹּל.", "וְכִי", "עִיגּוּל", "בְּעִיגּוּלִין", "דָּבָר", "בָּרִיא", "שֶׁתְּרוּמָה", "עָלְתָה", "בְיָדוֹ", "וְאַתְּ", "אָמַר", "קַל", "הוּא", "וְאַף", "הָכָא", "קַל", "הוּא.", "וִיתִיבִינֵיהּ", "שַׁנְיָיא", "בְעִיגּוּלִין", "שֶׁכְּבָר", "בָּטְלוּ.", "רִבִּי", "יוֹנָה", "וְרִבִּי", "יוֹסֵי", "תְּרֵיהוֹן", "בְּשֵׁם", "רִבִּי", "זְעִירָא", "אֲפִילוּ", "חִיטִּין", "בְחִיטִּין", "טוֹחֵן", "וּמַתִּיר."]

def participant (p : Person) : Bool :=
  if p = «kahana-terumot-figs» then decide ((attribution5.drop 3).take 2 = ["כַּהֲנָא", "שָׁאַל"]) else
  if p = «rabbi-yose-b-zevida» then decide ((attribution5.drop 31).take 5 = ["רִבִּי", "יוֹסֵי", "בְשֵׁם", "רִבִּי", "יוֹחָנָן"]) else
  if p = «rabbi-abahu» then decide ((attribution5.drop 44).take 2 = ["רִבִּי", "אַבָּהוּ"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((attribution5.drop 48).take 4 = ["רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ"]) else
  if p = «rabbi-yonah» then decide ((attribution5.drop 82).take 2 = ["רִבִּי", "יוֹנָה"]) else
  if p = «rav-zera» then decide ((attribution5.drop 87).take 3 = ["בְּשֵׁם", "רִבִּי", "זְעִירָא"]) else
  false

theorem counterexampleAtEveryScale (sacred : Nat) (ordinary : Nat) (unit : Nat) : (participant «kahana-terumot-figs» = true ∧
     participant «rabbi-yose-b-zevida» = true ∧
     participant «rabbi-abahu» = true ∧
     participant «rabbi-shimon-b-lakish» = true ∧
     participant «rabbi-yonah» = true ∧
     participant «rav-zera» = true) ∧
    (exampleCase «rabbi-yochanan-b-napacha» sacred ordinary unit → 0<sacred ∧ ¬majority «shmuel-(amora)» sacred ordinary) := by
  refine ⟨by decide, ?_⟩
  unfold majority exampleCase at *
  grind

theorem distanceFromMajority (sacred : Nat) (ordinary : Nat) (unit : Nat) : (participant «kahana-terumot-figs» = true ∧
     participant «rabbi-yose-b-zevida» = true ∧
     participant «rabbi-abahu» = true ∧
     participant «rabbi-shimon-b-lakish» = true ∧
     participant «rabbi-yonah» = true ∧
     participant «rav-zera» = true) ∧
    (exampleCase «rabbi-yochanan-b-napacha» sacred ordinary unit → ∀ n, (majority «shmuel-(amora)» (sacred+n) ordinary ↔ 98*unit<n)) := by
  refine ⟨by decide, ?_⟩
  unfold majority exampleCase at *
  grind

end Talmud.MinorityHeave
