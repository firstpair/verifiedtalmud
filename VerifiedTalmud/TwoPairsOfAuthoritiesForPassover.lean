import VerifiedTalmud.Catalog
/-! 1:8:2. Rabbi Yoḥanan appeals to Rabbi Akiva and Rabbi Ḥananya the deputy high priest. Reish Lakish appeals to Rabbi Eliezer and Rabbi Yehoshua. Their source lists are disjoint. For the two source lists in this discussion of the fourteenth, sharing even the first member of a list identifies the same report. -/
namespace Talmud.TwoPairsOfAuthoritiesForPassover
open Catalog

def words : List String := ["הלכה:", "מַהוּ", "בַפֶּסַח.", "בְּאַרְבָּעָה", "עָשָׂר.", "אָמַר", "רִבִּי", "יוֹחָנָן.", "מִדִּבְרֵי", "רִבִּי", "עֲקִיבָה", "מִדִּבְרֵי", "רִבִּי", "חֲנַנְיָה", "סְגַן", "הַכֹּהֲנִים.", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "אָמַר.", "מִדִּבְרֵי", "רִבִּי", "אֱלִיעֶזֶר", "וּמִדִּבְרֵי", "רִבִּי", "יְהוֹשֻׁעַ.", "אָמַר", "רִבִּי", "זְעִירָא", "קוֹמֵי", "רִבִּי", "יָסָי.", "עַל", "דַּעְתֵּיהּ", "דְּרִבִּי", "יוֹחָנָן", "נִיחָא.", "עַל", "דַּעְתֵּיהּ", "דְּרִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "מַה", "בָא", "רִבִּי", "לִיעֶזֶר", "וְרִבִּי", "יוֹשׁוּעַ", "לְכָאן.", "אָמַר", "לֵיהּ.", "תַּנָּיִין", "אִינּוּן.", "רִבִּי", "יָסָי", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "הַכֹּל", "מוֹדִין", "בְּשִׁשָּׁה", "עָשָׂר", "שֶׁשּׂוֹרְפִין", "תְּרוּמַה", "טְהוֹרָה", "וּטְמֵיאָה."]

def sources : Bool → List Person | true => [«rabbi-akiva»,«rabbi-hanina-segan-hakohanim»] | false => [«rabbi-eliezer-b-hyrcanus»,«rabbi-yehoshua-b-hananyah»]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 6).take 2 = ["רִבִּי", "יוֹחָנָן."]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 16).take 4 = ["רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ"]) else
  if p = «rabbi-akiva» then decide ((words.drop 9).take 2 = ["רִבִּי", "עֲקִיבָה"]) else
  if p = «rabbi-hanina-segan-hakohanim» then decide ((words.drop 12).take 4 = ["רִבִּי", "חֲנַנְיָה", "סְגַן", "הַכֹּהֲנִים."]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 22).take 2 = ["רִבִּי", "אֱלִיעֶזֶר"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 25).take 2 = ["רִבִּי", "יְהוֹשֻׁעַ."]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-hanina-segan-hakohanim» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 8).take 8 = ["מִדִּבְרֵי", "רִבִּי", "עֲקִיבָה", "מִדִּבְרֵי", "רִבִּי", "חֲנַנְיָה", "סְגַן", "הַכֹּהֲנִים."] ∧
     (words.drop 21).take 6 = ["מִדִּבְרֵי", "רִבִּי", "אֱלִיעֶזֶר", "וּמִדִּבְרֵי", "רִבִּי", "יְהוֹשֻׁעַ."]) ∧
    ((sources true).all (fun p => !(sources false).contains p) = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-hanina-segan-hakohanim» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 3).take 2 = ["בְּאַרְבָּעָה", "עָשָׂר."] ∧
     (words.drop 6).take 5 = ["רִבִּי", "יוֹחָנָן.", "מִדִּבְרֵי", "רִבִּי", "עֲקִיבָה"] ∧
     (words.drop 16).take 8 = ["רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "אָמַר.", "מִדִּבְרֵי", "רִבִּי", "אֱלִיעֶזֶר"]) ∧
    ((sources a).head? = (sources b).head? ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.TwoPairsOfAuthoritiesForPassover
