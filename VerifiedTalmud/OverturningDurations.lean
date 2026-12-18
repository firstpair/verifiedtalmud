import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.OverturningDurations
open Catalog

/- SOURCE: Jerusalem Talmud Moed Katan 3:5:26.
MODELING: Encode the opening durations as a six-day Friday baseline with a one-day twilight reduction followed in that sequence by up to two festival reductions. Do not merge the later personal reports. -/

def timeline (days : Nat) (lost : Nat) (festivals : Nat) (late : Prop) := festivals≤2 ∧ (festivals>0 → late) ∧ (late → lost=festivals+1) ∧ (¬late → lost=0) ∧ days+lost=6

def attribution26 : List String := ["כְּפִיַית", "הַמִּיטּוֹת", "פְּעָמִים", "עוֹשֶׂה", "שִׂשָּׁה", "חֲמִשָּׁה", "אַרְבָּעָה", "שְׁלֹשָׁה.", "בְּעֶרֶב", "שַׁבָּת", "שִׁשָּׁה.", "בְּעֶרֶב", "שַׁבָּת", "עִם", "דִּימְדוּמֵי", "חַמָּה", "חֲמִשָּׁה.", "יוֹם", "טוֹב", "לְאַחַר", "שַׁבָּת", "אַרְבָּעָה.", "שְׁנֵי", "יָמִים", "טוֹבִים", "שֶׁלְרֹאשׁ", "הַשָּׁנָה", "שְׁלֹשָׁה.", "חַד", "תַּלְמִיד", "מִן", "דְּרִבִּי", "מָנָא", "הוֹרִי", "לְחַד", "מִן", "קְרֵיבוֹי", "דִּנְשִׂיָיא.", "מִשֶּׁהוּא", "זוֹקְפָהּ", "שׁוּב", "אֵינוֹ", "כוֹפָהּ.", "כַּמָּה", "יָמִים", "הָיָה", "לוֹ.", "רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא", "בְשֵׁם", "רִבִּי", "יָסָא.", "שְׁנֵי", "יָמִים", "הָיָה", "לוֹ.", "רִבִּי", "בָּא", "רִבִּי", "אִמִּי", "רִבִּי", "יַעֲקֹב", "בַּר", "זַבְדִּי", "בְשֵׁם", "רִבִּי", "יִצְחָק.", "שְׁלֹשָׁה.", "רִבִּי", "חִינְנָא", "בַּר", "פַּפָּא", "הוֹרִי", "לִכְפוֹתָהּ", "אֲפִילוּ", "יוֹם", "אֶחָד.", "וְאִיתְחֲמִי", "לֵיהּ", "יַעַן", "כִּי", "מָרִיתָה.", "תַּנֵּי.", "הַדָּר", "בְּפוּנְדָּק", "אֵין", "מְחַיְיבִין", "אוֹתוֹ", "לִכִפּוֹת.", "דְּלָא", "יְהֲווֹן", "אָמְרִין.", "חָרָשׁ", "הוּא."]

def participant (p : Person) : Bool :=
  if p = «mana-mourning-count» then decide ((attribution26.drop 31).take 2 = ["דְּרִבִּי", "מָנָא"]) else
  if p = «rabbi-yaakov-b-acha» then decide ((attribution26.drop 47).take 4 = ["רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא"]) else
  if p = «rabbi-assi» then decide ((attribution26.drop 52).take 2 = ["רִבִּי", "יָסָא."]) else
  if p = «rabbi-abba» then decide ((attribution26.drop 58).take 2 = ["רִבִּי", "בָּא"]) else
  if p = «rabbi-ammi» then decide ((attribution26.drop 60).take 2 = ["רִבִּי", "אִמִּי"]) else
  if p = «rabbi-yaakov-b-zavdi» then decide ((attribution26.drop 62).take 4 = ["רִבִּי", "יַעֲקֹב", "בַּר", "זַבְדִּי"]) else
  if p = «rabbi-yitzhak» then decide ((attribution26.drop 67).take 2 = ["רִבִּי", "יִצְחָק."]) else
  if p = «rabbi-hanina-b-pappa» then decide ((attribution26.drop 70).take 4 = ["רִבִּי", "חִינְנָא", "בַּר", "פַּפָּא"]) else
  false

theorem minimumDuration (days : Nat) (lost : Nat) (festivals : Nat) (late : Prop) : (participant «mana-mourning-count» = true ∧
     participant «rabbi-yaakov-b-acha» = true ∧
     participant «rabbi-assi» = true ∧
     participant «rabbi-abba» = true ∧
     participant «rabbi-ammi» = true ∧
     participant «rabbi-yaakov-b-zavdi» = true ∧
     participant «rabbi-yitzhak» = true ∧
     participant «rabbi-hanina-b-pappa» = true) ∧
    (timeline days lost festivals late → days≥3 ∧ (days=3 ↔ festivals=2)) := by
  refine ⟨by decide, ?_⟩
  unfold timeline at *
  by_cases late <;> grind

theorem twilightOnly (days : Nat) (lost : Nat) (festivals : Nat) (late : Prop) : (participant «mana-mourning-count» = true ∧
     participant «rabbi-yaakov-b-acha» = true ∧
     participant «rabbi-assi» = true ∧
     participant «rabbi-abba» = true ∧
     participant «rabbi-ammi» = true ∧
     participant «rabbi-yaakov-b-zavdi» = true ∧
     participant «rabbi-yitzhak» = true ∧
     participant «rabbi-hanina-b-pappa» = true) ∧
    (timeline days lost festivals late → (days=5 ↔ late ∧ festivals=0)) := by
  refine ⟨by decide, ?_⟩
  unfold timeline at *
  by_cases late <;> grind

end Talmud.OverturningDurations
