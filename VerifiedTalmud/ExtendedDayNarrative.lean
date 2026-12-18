import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ExtendedDayNarrative
open Catalog

/- SOURCE: Jerusalem Talmud Ketubot 12:3:6.
MODELING: Use only the narrated order in Rabbi's eulogy, with strict ticks for successive tasks. The Hebrew begins Nathan, the English Nahman. No narrator identification assumed. -/

def account (p : Person) (home : Nat) (water : Nat) (light : Nat) (sunset : Nat) (call : Nat) := p=rabi ∧ home<water ∧ water<light ∧ light≤sunset ∧ call=sunset

def attribution6 : List String := ["רִבִּי", "נָתָן", "בְּשֵׁם", "רִבִּי", "מָנָא.", "מַעֲשֵׂה", "נִיסִּים", "נַעֲשׂוּ", "בְּאוֹתוֹ", "הַיּוֹם.", "עֶרֶב", "שַׁבָּת", "הָיָה", "וְנִכְנְסוּ", "כָּל", "הָעַיָירוֹת", "לְהַסְפִּידוֹ.", "וְאַישֵׁרוֹנֵיהּ", "תְּמַנֵּי", "עֶשְׂרֵה", "(בניסָן)", "[כְּנִישָׁן]", "וְאַחְתּוֹנֵיהּ", "לְבֵית", "שָׁרַיי.", "וְתָלַת", "לוֹן", "יוֹמָא", "עַד", "שֶׁהָיָה", "כַּל", "אֶחָד", "וְאֶחָד", "מַגִּיעַ", "לְבֵיתוֹ", "וּמְמַלֵּא", "לוֹ", "חָבִית", "שֶׁלְּמַיִם", "וּמַדְלִיק", "אֶת", "הַנֵּר.", "כֵּיוָן", "שֶׁשָּׁקְעָה", "הַחַמָּה", "קָרָא", "הַגֶּבֶר.", "שָׁרְיָין", "מְצִיקִין.", "אָמְרִין.", "דִּילְמָא", "דְחַלְּלִינָן", "שׁוּבְתָא.", "וָאָתִת", "בַּת", "קוֹל", "וְאָמְרָה", "לְהוֹן.", "כָּל", "מִי", "שֶׁלֹּא", "נִתְעַצֵּל", "בְהֶסְפֵּידוֹ", "שֶׁלְּרִבִּי", "יְהֵא", "מְבוּשָּׂר", "לְחַיֵּי", "הָעוֹלָם", "הַבָּא", "בַּר", "מִן", "קַצְרָה.", "כֵּיוָן", "דְּשָׁמַע", "כֵּן", "סְלִיק", "לְאִיגְרָא", "וּטְלִיק", "גַּרְמֵיהּ", "וּמִית.", "נְפָקַת", "בְּרַת", "קָלָא", "וְאָמְרָת", "וַאֲפִילוּ", "קַצְרָא."]

def participant (p : Person) : Bool :=
  if p = «nathan-rebbi-funeral» then decide ((attribution6.drop 0).take 2 = ["רִבִּי", "נָתָן"]) else
  if p = «mana-rebbi-funeral» then decide ((attribution6.drop 3).take 2 = ["רִבִּי", "מָנָא."]) else
  false

theorem dawnSignal (home : Nat) (water : Nat) (light : Nat) (sunset : Nat) (call : Nat) : (participant «nathan-rebbi-funeral» = true ∧
     participant «mana-rebbi-funeral» = true) ∧
    (account rabi home water light sunset call → home+2≤call ∧ light≤call) := by
  refine ⟨by decide, ?_⟩
  unfold account at *
  grind

theorem minimalInterval (home : Nat) (water : Nat) (light : Nat) (sunset : Nat) (call : Nat) : (participant «nathan-rebbi-funeral» = true ∧
     participant «mana-rebbi-funeral» = true) ∧
    (account rabi home water light sunset call → call=home+2 → water=home+1 ∧ light=sunset) := by
  refine ⟨by decide, ?_⟩
  unfold account at *
  grind

end Talmud.ExtendedDayNarrative
