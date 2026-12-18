import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.BathyraCrown
open Catalog
set_option autoImplicit false

def comparison (p : Person) (k r : Prop) := (p=«jonathan1» ∧ k) ∨ (p=«rabbi-elazar-b-azaryah» ∧ r)

def attribution7 : List String := ["אָמַר", "רִבִּי", "מָנָא.", "אֲנָא", "שְׁמָעִית", "מֵרִבִּי", "יוּדָן", "וּמִן", "כָּל", "רַבָּנִין.", "מִפְּנֵי", "מַה", "נוֹהֲגִין", "בְּבֵית", "דִּין", "שֶׁלְמַטָּן", "בְּכָבוֹד.", "שֶׁלֹּא", "יִרְבּוּ", "הַמַּחֲלוֹקֹת", "בְּיִשְׂרָאֵל.", "שְׁלֹשָׁה", "הִנִּיחוּ", "כִתְרָן", "בָּעוֹלָם", "הַזֶּה", "וְיָרְשׁוּ", "חַיֵּי", "הָעוֹלָם", "הַבָּא.", "וְאֵילּוּ", "הֵן.", "יוֹנָתָן", "בֶּן", "שָׁאוּל.", "וְאֶלְעָזָר", "בֶּן", "עֲזַרְיָה.", "וְזִקְנֵי", "בְּתֵירָה.", "יוֹנָתָן", "בֶּן", "שָׁאוּל.", "אָמַר", "רִבִּי", "לָא.", "אֲפִילוּ", "נָשִׁים", "מֵאֲחוֹרֵי", "הַקַּורָיִין", "יוֹדְעוֹת", "הָיוּ", "שֶׁדָּוִד", "עָתִיד", "לִמְלוֹךְ.", "אֶלְעָזָר", "בֶּן", "עֲזַרְיָה", "תְנַיָין", "הֲוָה.", "לֵית", "לָךְ", "כְּהָדָא", "דְזִקְנֵי", "בְּתֵירָה", "דְּשָׁרוֹן", "גַּרְמוֹן", "מִן", "נְשִׂייוּתָא", "וּמְנוּנֵיהּ", "נָשִׂיא.", "רַבָּנִין", "דְּקַיְסָרִין", "אָמְרִין.", "אַף", "רִבִּי", "חֲנִינָה", "דְצִיפּוֹרִין", "לְרִבִּי", "מָנָא.", "אָמַר", "רִבִּי", "יוֹשׁוּעַ", "בֵּן", "קָבֻסַיי.", "כָּל", "יָמַיי", "הָיִיתִי", "בוֹרֵחַ", "מִן", "הַשְּׂרָרָה.", "עַכְשָׁיו", "שֶׁנִּכְנַסְתִּי.", "כָּל", "מִי", "שֶׁהוּא", "בָּא", "וּמוֹצִיאֵנִי.", "כְּקוֹמְקוּם", "הַזֶּה", "אֲנִי", "יוֹרֵד", "לוֹ.", "מַה", "הַקּוֹמְקוּם", "הַזֶּה", "כוֹוֶה", "וּמַפְצִיעַ", "וּמְפַחֵם", "בּוֹ.", "כָּךְ", "אֲנִי", "יוֹרֵד", "לוֹ.", "אָמַר", "רִבִּי", "יוֹסֵי", "בֵירִבִּי", "בּוּן.", "חַס", "וְשָׁלוֹם", "דַּהֲוָה", "בָעֵי", "לָהּ.", "אֶלָּא", "דַהֲוָה", "אֲמַר.", "מָאן", "יֵימַר", "לִי", "דְּחוֹרָן", "מְקַדֵּשׁ", "שֵׁם", "שְׁמַיָּא", "דִּכְוָותִי."]

def participant (p : Person) : Bool :=
  if p = «mana-bathyra» then decide ((attribution7.drop 0).take 3 = ["אָמַר", "רִבִּי", "מָנָא."]) else
  if p = «rabbi-yudan» then decide ((attribution7.drop 5).take 2 = ["מֵרִבִּי", "יוּדָן"]) else
  if p = «king-saul» then decide ((attribution7.drop 30).take 5 = ["וְאֵילּוּ", "הֵן.", "יוֹנָתָן", "בֶּן", "שָׁאוּל."]) else
  if p = «rabbi-ila-jerusalem» then decide ((attribution7.drop 44).take 2 = ["רִבִּי", "לָא."]) else
  if p = «king-david» then decide ((attribution7.drop 52).take 1 = ["שֶׁדָּוִד"]) else
  if p = «hillel» then decide ((attribution7.drop 69).take 2 = ["וּמְנוּנֵיהּ", "נָשִׂיא."]) else
  if p = «rebbi-hanina-of-sepphoris» then decide ((attribution7.drop 75).take 3 = ["רִבִּי", "חֲנִינָה", "דְצִיפּוֹרִין"]) else
  if p = «joshua-ben-qabusai» then decide ((attribution7.drop 81).take 4 = ["רִבִּי", "יוֹשׁוּעַ", "בֵּן", "קָבֻסַיי."]) else
  if p = «rebbi-yose-b-rebbu-abun» then decide ((attribution7.drop 115).take 4 = ["רִבִּי", "יוֹסֵי", "בֵירִבִּי", "בּוּן."]) else
  false

theorem limits (k r : Prop) (x : comparison «jonathan1» k r) (y : comparison «rabbi-elazar-b-azaryah» k r) : (participant «mana-bathyra» = true ∧
     participant «rabbi-yudan» = true ∧
     participant «king-saul» = true ∧
     participant «rabbi-ila-jerusalem» = true ∧
     participant «king-david» = true ∧
     participant «hillel» = true ∧
     participant «rebbi-hanina-of-sepphoris» = true ∧
     participant «joshua-ben-qabusai» = true ∧
     participant «rebbi-yose-b-rebbu-abun» = true) ∧
    (k ∧ r ∧ ¬(¬k ∧ ¬r)) := by
  refine ⟨by decide, ?_⟩
  have distinct : «jonathan1» ≠ «rabbi-elazar-b-azaryah» := by decide
  unfold comparison at *
  grind

theorem difference (k r : Prop) : (participant «mana-bathyra» = true ∧
     participant «rabbi-yudan» = true ∧
     participant «king-saul» = true ∧
     participant «rabbi-ila-jerusalem» = true ∧
     participant «king-david» = true ∧
     participant «hillel» = true ∧
     participant «rebbi-hanina-of-sepphoris» = true ∧
     participant «joshua-ben-qabusai» = true ∧
     participant «rebbi-yose-b-rebbu-abun» = true) ∧
    ((comparison «jonathan1» k r ↔ comparison «rabbi-elazar-b-azaryah» k r) ↔ (k ↔ r)) := by
  refine ⟨by decide, ?_⟩
  have distinct : «jonathan1» ≠ «rabbi-elazar-b-azaryah» := by decide
  unfold comparison at *
  grind

end Talmud.BathyraCrown
