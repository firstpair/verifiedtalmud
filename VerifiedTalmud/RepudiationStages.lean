import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.RepudiationStages
open Catalog
set_option autoImplicit false

def stages (p : Person) (b c m : Nat) (z r : Prop) := p=«rav-zera» ∧ (b≤c ∧ (z ↔ b<m) ∧ (r ↔ c<m))

def attribution8 : List String := ["רִבִּי", "אַבָּהוּ", "רִבִּי", "לָעֲזָר", "בְשֵׁם", "רִבִי", "הוֹשַׁעְיָה.", "הֲלָכָה", "כְּרִבִּי", "יוּדָן.", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי", "אָמַר.", "הֲלָכָה", "כְּרִבִּי", "יוּדָה.", "אָתָא", "עוֹבְדָא", "קוֹמֵי", "רִבִּי", "יַסָּא.", "אָמַר.", "אֵיזְלוֹן", "לְגַבֵּי", "רִבִּי", "אַבָּהוּ", "דְּאִית", "לֵיהּ", "אוּלְפָן.", "הֲלָכָה", "כְּרִבִּי", "יוּדָה.", "אֲנָן", "לֵית", "לָן", "אוּלְפָן.", "הֲלָכָה", "כְּרִבִּי", "יוּדָה.", "רִבִּי", "חֲנִינָה", "אָמַר.", "הֲלָכָה", "כְּרִבִּי", "יוּדָה.", "רִבִּי", "יוֹחָנָן", "אָמַר", "לְצִיפּוֹרַיָיא.", "אַתּוּן", "אָמְרִין", "בְּשֵׁם", "רִבִּי", "חֲנִינָה.", "הֲלָכָה", "כְּרִבִּי", "יוּדָה.", "וְלֵית", "הִיא", "כֵן.", "מַאי", "כְדוֹן.", "חֲבֵרַיָיא", "בְשֵׁם", "רִבִּי", "חֲנִינָה.", "מוֹדֵיי", "רִבִּי", "יְהוּדָה", "שֶׁאִם", "נִבְעֲלָה", "מִשֶּׁהֵבִיאָה", "שְׁתֵי", "שְׂעָרוֹת", "שֶׁאֵין", "יְכוֹלָה", "לְמָאֵן.", "רִבִּי", "זְעוּרָה", "בְשֵׁם", "רִבִּי", "חֲנִינָה.", "מוֹדֵיי", "רִבִּי", "יוּדָה", "שֶׁאִם", "נִתְקַדְּשָׁה", "מִשֶּׁהֵבִיאָה", "שְׁתֵי", "שְׂעָרוֹת", "שֶׁאֵינָה", "יְכוֹלָה", "לְמָאֵן.", "עַל", "דַּעְתֵּיהּ", "דְּרִבִּי", "זְעוּרָה", "דְאָמַר.", "נִתְקַדְּשָׁה", "מִשֶׁהֵבִיאָה", "שְׁתֵי", "שְׂעָרוֹת.", "הָא", "אִם", "נִתְקַדְּשָׁה", "עַד", "שֶׁלֹּא", "הֵבִיאָה", "שְׁתֵי", "שְׂעָרוֹת", "וְנִבְעֲלָה", "מִשֶּׁהֵבִיאָה", "שְּׁתֵי", "שְׂעָרוֹת", "יְכוֹלָה", "הִיא", "לְמָאֵן.", "נִיחָא.", "עַל", "דַעְתִּין", "דַּחֲבֵרַיָּא", "דְּאִינּוּן", "אָמְרִין.", "נִבְעֲלָה", "מִשֶּׁהֵבִיאָה", "שְׁתֵי", "שְׂעָרוֹת.", "הָא", "אִם", "נִבְעֲלָה", "עַד", "שֶׁלֹּא", "הֵבִיאָה", "שְׁתֵי", "שְׂעָרוֹת", "יְכוֹלָה", "הִיא", "לְמָאֵן."]

def participant (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((attribution8.drop 0).take 3 = ["רִבִּי", "אַבָּהוּ", "רִבִּי"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((attribution8.drop 2).take 2 = ["רִבִּי", "לָעֲזָר"]) else
  if p = «rabbi-oshaya» then decide ((attribution8.drop 5).take 2 = ["רִבִי", "הוֹשַׁעְיָה."]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((attribution8.drop 14).take 5 = ["אָמַר.", "הֲלָכָה", "כְּרִבִּי", "יוּדָה.", "אָתָא"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((attribution8.drop 10).take 4 = ["רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי"]) else
  if p = «rabbi-assi» then decide ((attribution8.drop 21).take 2 = ["רִבִּי", "יַסָּא."]) else
  if p = «rabbi-chanina-b-chama» then decide ((attribution8.drop 41).take 3 = ["רִבִּי", "חֲנִינָה", "אָמַר."]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution8.drop 47).take 2 = ["רִבִּי", "יוֹחָנָן"]) else
  false

theorem difference (b c m : Nat) (z r : Prop) (x : stages «rav-zera» b c m z r) : (participant «rabbi-abahu» = true ∧
     participant «rabbi-elazar-b-pedat» = true ∧
     participant «rabbi-oshaya» = true ∧
     participant «rabbi-yehudah-b-ilai» = true ∧
     participant «rabbi-yehoshua-b-levi» = true ∧
     participant «rabbi-assi» = true ∧
     participant «rabbi-chanina-b-chama» = true ∧
     participant «rabbi-yochanan-b-napacha» = true) ∧
    ((r → z) ∧ (¬(z ↔ r) ↔ b<m ∧ m≤c)) := by
  refine ⟨by decide, ?_⟩
  unfold stages at *
  grind

theorem delay (b c m k : Nat) (z r : Prop) (x : stages «rav-zera» b c m z r) : (participant «rabbi-abahu» = true ∧
     participant «rabbi-elazar-b-pedat» = true ∧
     participant «rabbi-oshaya» = true ∧
     participant «rabbi-yehudah-b-ilai» = true ∧
     participant «rabbi-yehoshua-b-levi» = true ∧
     participant «rabbi-assi» = true ∧
     participant «rabbi-chanina-b-chama» = true ∧
     participant «rabbi-yochanan-b-napacha» = true) ∧
    (stages «rav-zera» b (c+k) m z (r ∧ c+k<m)) := by
  refine ⟨by decide, ?_⟩
  unfold stages at *
  grind

end Talmud.RepudiationStages
