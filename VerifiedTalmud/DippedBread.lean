import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.DippedBread
open Catalog

/- SOURCE: Jerusalem Talmud Nazir 6:1:14.
MODELING: Use Akiva’s combined quantity and compare the qualifying demand for wine alone to reach an olive. Measures are commensurate. -/

def combined (p : Person) (bread : Nat) (wine : Nat) (olive : Nat) := p=Person.akiva ∧ olive≤bread+wine

def wineOnly (wine : Nat) (olive : Nat) := olive≤wine

def attribution14 : List String := ["רִבִּי", "עֲקִיבָה", "אוֹמֵר", "אֲפִילוּ", "שָׁרָה", "פִיתּוֹ", "בַיַּיִן", "וְיֵשׁ", "בָּהּ", "כְּדֵי", "לְצָרַף", "כַּזַּיִת", "חַיָיב.", "אָמַר", "רִבִּי", "חֲנַנְיָה.", "וְהוּא", "דִשְׁרָיֵיהּ", "בִּכְזַיִת", "יַיִן.", "רִבִּי", "אִימִּי", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "כּוֹס", "מָזוּג", "מִשׁוּם", "מִשְׁרָה", "לוֹקִין", "עָלָיו.", "הָדָא", "דְאַתְּ", "אָמַר", "בְּשֶׁלֹּא", "הִתְרוּ", "בוֹ", "מִשׁוּם", "מִשְׁרָה.", "אֲבָל", "אִם", "הִתְרוּ", "בוֹ", "מִשׁוּם", "מִשְׁרָה", "לֹא", "בְדָא.", "כְּתִיב", "וְכָל", "מִשְׁרַת", "עֲנָבִים", "לֹא", "יִשְׁתֶּה.", "אֵין", "לִי", "אֶלָּא", "מִשְׁרַת", "עֲנָבִים.", "מִשְׁרַת", "חַרְצַנִּים", "מְנַיִין.", "תַּלמוּד", "לוֹמַר", "מִשְׁרַת", "וְכָל", "מִשְׁרַת.", "לְרַבּוֹת", "כָּל", "הַמִּשְׁרִיּוֹת", "לְמִשְׁרָה.", "מִשְׁרַת", "יַיִן", "בְּיַיִן", "מִצְטָרְפִין.", "מִשְׁרַת", "עֲנָבִים", "בָּעֲנָבִים", "מִצְטָרְפִין.", "מִשְׁרַת", "עֲנָבִים", "בְּיַיִן", "מָהוּ", "שֶׁיִּצְטָרְפוּ.", "אָכַל", "חֲצִי", "זַיִת", "יַיִן", "וַחֲצִי", "זַיִת", "מִשְׁרָה", "אֵינוֹ", "חַיָיב.", "זֶה", "בִּפְנֵי", "עַצְמוֹ", "וְזֶה", "בִּפְנֵי", "עַצְמוֹ", "פָּטוּר.", "מִפְּנֵי", "שֶׁצִּירֵף", "חַיָיב.", "אָכַל", "כְּזַיִת", "יַיִן", "וּכְזַיִת", "מִשְׁרָה", "אֵינוֹ", "חַיָיב", "אֶלָּא", "אַחַת.", "זֶה", "בִּפְנֵי", "עַצְמוֹ", "וְזֶה", "בִּפְנֵי", "עַצְמוֹ", "חַיָיב", "שְׁתַּיִם.", "מִפְּנֵי", "שֶׁצִּירֵף", "לֹא", "יְהֵא", "חַיָיב", "אֶלָּא", "אַחַת."]

def participant (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((attribution14.drop 14).take 2 = ["רִבִּי", "חֲנַנְיָה."]) else
  if p = «rabbi-ammi» then decide ((attribution14.drop 20).take 2 = ["רִבִּי", "אִימִּי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution14.drop 23).take 2 = ["רִבִּי", "יוֹחָנָן."]) else
  false

theorem extraReach (bread : Nat) (wine : Nat) (olive : Nat) : (participant «rabbi-chanina-b-chama» = true ∧
     participant «rabbi-ammi» = true ∧
     participant «rabbi-yochanan-b-napacha» = true) ∧
    (¬wineOnly wine olive → (combined Person.akiva bread wine olive ↔ olive-wine≤bread)) := by
  refine ⟨by decide, ?_⟩
  unfold combined wineOnly at *
  grind

theorem lastIncrement (bread : Nat) (wine : Nat) (olive : Nat) : (participant «rabbi-chanina-b-chama» = true ∧
     participant «rabbi-ammi» = true ∧
     participant «rabbi-yochanan-b-napacha» = true) ∧
    (¬combined Person.akiva bread wine olive ∧ combined Person.akiva (bread+1) wine olive ↔ bread+wine+1=olive) := by
  refine ⟨by decide, ?_⟩
  unfold combined at *
  grind

end Talmud.DippedBread
