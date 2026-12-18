import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ChildrenAtAssembly
open Catalog

/- SOURCE: Jerusalem Talmud Sotah 3:4:6.
MODELING: Compare a direct instructional rationale with Eleazar ben Azaria's additional rationale of reward for those bringing children. Do not presume no child learns. -/

def instruction (learns : Prop) (hears : Prop) := learns ∨ hears

def wider (p : Person) (learns : Prop) (hears : Prop) (brought : Prop) (reward : Prop) := p=«rabbi-elazar-b-azaryah» ∧ (learns ∨ hears ∨ (brought ∧ reward))

def attribution6 : List String := ["וּבֵן", "עַזַּאי", "דְּלֹא", "כְרִבִּי", "לָעְזָר", "בֶּן", "עֲזַרְיָה.", "דְּתָנֵּי.", "מַעֲשֶׂה", "בְּרִבִּי", "יוֹחָנָן", "בֶּן", "בְּרוֹקָה", "וְרִבִּי", "אֶלְעָזָר", "חַסְמָא", "שֶׁהָיוּ", "מְהַלְּכִין", "מִיַּבְנֶה", "לְלוֹד.", "וְהִקְבִילוּ", "אֶת", "רִבִּי", "יְהוֹשֻׁעַ", "בִּבְקִיעִין.", "אָמַר", "לָהֶן.", "מַה", "חִידּוּשׁ", "הָיָה", "לָכֶם", "בְּבֵית", "הַמִּדְרָשׁ", "הַיּוֹם.", "וְאָמְרוּ", "לוֹ.", "הַכֹּל", "תַּלְמִידֶיךָ", "וּמֵימֶיךָ", "אָנוּ", "שׁוֹתִים.", "אָמַר", "לָהֶן.", "אֲפִילוּ", "כֵן", "אֵי", "אֶיפְשָׁר", "לְבֵית", "הַמִּדְרָשׁ", "שֶׁלֹּא", "יְהֵא", "בוֹ", "דָבָר", "חָדָשׁ", "בְּכָל", "יוֹם.", "מִי", "שָׁבַת", "שָׁם.", "אָמְרוּ", "לוֹ.", "רִבִּי", "לָעְזָר", "בֶּן", "עֲזַרְיָה.", "וּמַה", "הָיְתָה", "פָרַשְׁתּוֹ.", "הַקְהֵל", "אֶת", "הָעָם", "הָאֲנָשִׁים", "וְהַנָּשִׁים", "וְהַטָּף.", "וּמַה", "אָמַר", "בָּהּ.", "הוֹאִיל", "וְהָאֲנָשִׁים", "בָּאִין", "לִלְמוֹד", "וְהַנָּשִׁים", "בָּאוֹת", "לִשְׁמוֹעַ.", "הַטָּף", "לָמָּה", "בָא.", "אֶלָּא", "לִיתֵּן", "שָׂכָר", "לַמְּבִיאֵיהֶן.", "אָמַר", "לָהֶן.", "אֵין", "הַדּוֹר", "יָתוֹם", "שֶׁרִבִּי", "אֶלְעָזָר", "בֶּן", "עֲזַרְיָה", "שָׁרוּי", "בְתוֹכוֹ."]

def participant (p : Person) : Bool :=
  if p = «shimon-b-azzai» then decide ((attribution6.drop 0).take 2 = ["וּבֵן", "עַזַּאי"]) else
  if p = «rabbi-yohanan-b-berokah» then decide ((attribution6.drop 9).take 4 = ["בְּרִבִּי", "יוֹחָנָן", "בֶּן", "בְּרוֹקָה"]) else
  if p = «rabbi-elazar-hisma» then decide ((attribution6.drop 13).take 3 = ["וְרִבִּי", "אֶלְעָזָר", "חַסְמָא"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((attribution6.drop 22).take 2 = ["רִבִּי", "יְהוֹשֻׁעַ"]) else
  false

theorem extraRationale (learns : Prop) (hears : Prop) (brought : Prop) (reward : Prop) : (participant «shimon-b-azzai» = true ∧
     participant «rabbi-yohanan-b-berokah» = true ∧
     participant «rabbi-elazar-hisma» = true ∧
     participant «rabbi-yehoshua-b-hananyah» = true) ∧
    (¬instruction learns hears → (wider «rabbi-elazar-b-azaryah» learns hears brought reward ↔ brought ∧ reward)) := by
  refine ⟨by decide, ?_⟩
  unfold instruction wider at *
  grind

theorem whenRewardIsDecisive (learns : Prop) (hears : Prop) (brought : Prop) : (participant «shimon-b-azzai» = true ∧
     participant «rabbi-yohanan-b-berokah» = true ∧
     participant «rabbi-elazar-hisma» = true ∧
     participant «rabbi-yehoshua-b-hananyah» = true) ∧
    (¬(wider «rabbi-elazar-b-azaryah» learns hears brought True ↔ wider «rabbi-elazar-b-azaryah» learns hears brought False) ↔ brought ∧ ¬instruction learns hears) := by
  refine ⟨by decide, ?_⟩
  unfold instruction wider at *
  grind

end Talmud.ChildrenAtAssembly
