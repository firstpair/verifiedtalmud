import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.SubmergedLineage
open Catalog
set_option autoImplicit false

def inquiry (p : Person) (s i u v : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((s → ¬i) ∧ (s → ¬u) ∧ (u → v))

def attribution11 : List String := ["אָמַר", "רִבִּי", "יוֹחָנָן.", "כָּל", "מִשְׁפָּחָה", "שֶׁנִּשְׁתַּקֵּעַ", "בָּהּ", "פְּסוּל", "אֵין", "מְדַקְדְּקִין", "אַחֲרֶיהָ.", "אָמַר", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ.", "מַתְנִיתָא", "אָמְרָה", "כֵן.", "מִשְׁפַּחַת", "בֵּית", "צְרִיפָה", "הָיְתָה", "בְּעֶבֶר", "הַיַּרְדֵן", "וְרִיחֲקָהּ", "בֶּן", "צִיּוֹן", "בִּזְרוֹעַ.", "וְעוֹד", "אֲחֶרֶת", "הָיְתָה", "שָׁם", "וְקָרְבָהּ", "בֶּן", "צִיּוֹן", "בִּזְרוֹעַ.", "אַף", "עַל", "פִּי", "כֵן", "לֹא", "בִיקְּשׁוּ", "חֲכָמִים", "לְפַרְסְמָן.", "אֲבָל", "חֲכָמִים", "מוֹסְרִין", "אוֹתָן", "לִבְנֵיהֶן", "וּלְתַלְמִידֵיהֶן", "פַּעֲמַיִים", "בַּשָּׁבוּעַ.", "אָמַר", "רִבִּי", "יוֹחָנָן.", "הָעֲבוֹדָה", "שֶׁאיני", "מַכִּירָן", "וְנִשְׁתַּקְּעוּ", "בָהֶן", "גְּדוֹלֵי", "הַדּוֹר.", "אָמַר", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי.", "חֲמֵשֶׁת", "אֲלָפִים", "עֲבָדִים", "הָיוּ", "לוֹ", "לְפַשְׁחוּר", "בֶּן", "אִמֵּר", "הַכֹּהֵן", "וְכוּלָּן", "נִשְׁתַּקְּעוּ", "בִכְהוּנָּה", "גְדוֹלָה.", "הֵן", "הֵן", "עַזֵּי", "פָנִים", "שֶׁבַּכְּהוּנָּה.", "אָמַר", "רִבִּי", "לָעְזָר.", "עִיקַּר", "טִירוֹנִיָיא", "שֶׁבָּהֶן", "וְעַמְּךָ", "כִּמְרִיבֵי", "כֹהֵן.", "אָמַר", "רִבִּי", "אַבָּהוּ", "שְׁלֹשׁ", "עֶשְׂרֵה", "עַיָירוֹת", "נִשְׁתַּקְּעוּ", "בַּכּוּתִיים", "בִּימֵי", "הַשְּׁמָד.", "אָמְרִין", "הָדָא", "עִירוֹ", "דְמוֹשְׁהָן", "מִינֵּיהוֹן."]

def participant (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((attribution11.drop 12).take 4 = ["רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ."]) else
  if p = «ben-tziyyon» then decide ((attribution11.drop 25).take 3 = ["וְרִיחֲקָהּ", "בֶּן", "צִיּוֹן"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((attribution11.drop 64).take 4 = ["רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי."]) else
  if p = «pashhur-b-immer» then decide ((attribution11.drop 73).take 3 = ["לְפַשְׁחוּר", "בֶּן", "אִמֵּר"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((attribution11.drop 87).take 2 = ["רִבִּי", "לָעְזָר."]) else
  if p = «rabbi-abahu» then decide ((attribution11.drop 96).take 2 = ["רִבִּי", "אַבָּהוּ"]) else
  false

theorem publicCase (s i u v : Prop) (x : inquiry «rabbi-yochanan-b-napacha» s i u v) (q : i ∨ u) : (participant «rabbi-shimon-b-lakish» = true ∧
     participant «ben-tziyyon» = true ∧
     participant «rabbi-yehoshua-b-levi» = true ∧
     participant «pashhur-b-immer» = true ∧
     participant «rabbi-elazar-b-pedat» = true ∧
     participant «rabbi-abahu» = true) ∧
    (¬s ∧ (¬i → v)) := by
  refine ⟨by decide, ?_⟩
  unfold inquiry at *
  grind

theorem privateRecord (s i u : Prop) : (participant «rabbi-shimon-b-lakish» = true ∧
     participant «ben-tziyyon» = true ∧
     participant «rabbi-yehoshua-b-levi» = true ∧
     participant «pashhur-b-immer» = true ∧
     participant «rabbi-elazar-b-pedat» = true ∧
     participant «rabbi-abahu» = true) ∧
    ((inquiry «rabbi-yochanan-b-napacha» s i u False ∧ inquiry «rabbi-yochanan-b-napacha» s i u True) ↔ ¬u ∧ ¬(s ∧ i)) := by
  refine ⟨by decide, ?_⟩
  unfold inquiry at *
  grind

end Talmud.SubmergedLineage
