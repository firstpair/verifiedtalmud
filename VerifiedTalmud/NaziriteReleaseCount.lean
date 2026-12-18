import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Nazir 8:2:13. Rabbi Shimon’s cited statement releases two restrictions once one of the blood applications is made.
MODEL: Count completed applications in two batches. Other independent prohibitions are not tested.
-/
namespace Talmud.NaziriteReleaseCount
open Catalog

def test (v : Person) (x y : Nat) := v=«shimon-bar-yochai» ∧ (1≤x+y)

def attribution13 : List String := ["תִּגְלַחַת", "מִצְוָה", "מָהוּ", "שֶׁתִּדְחֶה", "לְתִגְלַחַת", "הָרְשׁוּת.", "נִישְׁמְעִינָהּ", "מִן", "הָדָא.", "וּמְגַלֵּחַ", "רֹאשׁוֹ", "וּזְקָנוֹ", "וְגַבּוֹת", "עֵינָיו", "כְּדֶרֶךְ", "שֶׁמְצוֹרָעִין", "מְגַלְּחִין.", "וְחָשׁ", "לוֹמַר.", "שֶׁמָּא", "תִּגְלַחַת", "מִצְוָה", "הָיְיתָ.", "רִבִּי", "זְעִירָא", "בְשֵׁם", "רִבִּי", "יוּדָן.", "מַתְנִיתָא", "אָמְרָה", "כֵן.", "שְׁרִבִּי", "שִׁמְעוֹן", "אוֹמֵר.", "כֵּיוָן", "שֶׁנִּזְרַק", "עָלָיו", "אֶחָד", "מִן", "הַדָּמִין", "הוּתַּר", "הַנָּזִיר", "לִשְׁתּוֹת", "יַיִן", "וְלִיטַּמֵּא", "לַמֵּתִים.", "וְאֵינוֹ", "אָסוּר", "אֶלָּא", "מִשּׁוּם", "בַּל", "תַּשְׁחִת.", "שְׁמוּאֵל", "בַּר", "אַבָּא", "אָמַר.", "תִּיפְתָּר", "בְּסָרִיס.", "וְהָא", "תַנִּינָן", "זָקָן.", "אִית", "לָךְ", "מֵימַר", "סָרִיס.", "לֵית", "לָךְ", "אֶלָּא", "כִּדְאָמַר", "רִבִּי", "יַעֲקֹב", "בְּשֵׁם", "רִבִּי", "יוֹחָנָן.", "נְטָלָן", "מִלְּמַטָּן", "לְמַעֲלָן", "אָסוּר.", "רִבִּי", "יוֹסֵי", "בַּר", "אָבִין", "אָמַר.", "לֹא", "שַׁנְיָיא.", "הִיא", "לְמַטָּן", "לְמַעֲלָן", "הִיא", "לְמַעֲלָה", "לְמַטָּן."]

def participant (p : Person) : Bool :=
  if p = «rav-zera» then decide ((attribution13.drop 23).take 2 = ["רִבִּי", "זְעִירָא"]) else
  if p = «rabbi-yudan» then decide ((attribution13.drop 26).take 2 = ["רִבִּי", "יוּדָן."]) else
  if p = «rav-shmuel-b-abba» then decide ((attribution13.drop 52).take 3 = ["שְׁמוּאֵל", "בַּר", "אַבָּא"]) else
  if p = «jacob-nazir-release» then decide ((attribution13.drop 69).take 2 = ["רִבִּי", "יַעֲקֹב"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution13.drop 72).take 2 = ["רִבִּי", "יוֹחָנָן."]) else
  if p = «rebbi-yose-b-rebbu-abun» then decide ((attribution13.drop 78).take 4 = ["רִבִּי", "יוֹסֵי", "בַּר", "אָבִין"]) else
  false

theorem criterion (x y : Nat) :
    (participant «rav-zera» = true ∧
     participant «rabbi-yudan» = true ∧
     participant «rav-shmuel-b-abba» = true ∧
     participant «jacob-nazir-release» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rebbi-yose-b-rebbu-abun» = true) ∧
    (test «shimon-bar-yochai» x y ↔ test «shimon-bar-yochai» x 0 ∨ test «shimon-bar-yochai» 0 y) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (x y : Nat) :
    (participant «rav-zera» = true ∧
     participant «rabbi-yudan» = true ∧
     participant «rav-shmuel-b-abba» = true ∧
     participant «jacob-nazir-release» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rebbi-yose-b-rebbu-abun» = true) ∧
    (test «shimon-bar-yochai» (x+1) y ∧ ¬test «shimon-bar-yochai» x y ↔ x=0 ∧ y=0) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.NaziriteReleaseCount
