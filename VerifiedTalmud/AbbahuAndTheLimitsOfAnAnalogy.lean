import VerifiedTalmud.Catalog
/-! 8:3:7. Treat lineage and sanction as distinct checks on an analogy. In a model accepting a received teaching independently, switching from inference to tradition changes acceptance precisely if at least one check fails. Changing only the answer to the lineage objection matters exactly when the argument rests on inference and passes the other check. The speaker ultimately claims a received teaching supported by the verse. -/
namespace Talmud.AbbahuAndTheLimitsOfAnAnalogy
open Catalog

def words : List String := ["אָמְרוּ", "לוֹ", "אִם", "הֲלָכָה", "נְקַבֵּל.", "אִם", "לַדִּין", "יֵשׁ", "תְּשׁוּבָה.", "מַה", "הָיָה", "לָהֶם", "לְהָשִׁיב.", "רִבִּי", "אַבָּהוּ", "בְשֵׁם", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "חֲנִינָה.", "הֲרֵי", "בֶן", "בְּנוֹ", "וּבֶן", "בִּתּוֹ", "הֲרֵי", "הֵן", "אֲסוּרִין", "עַד", "שְׁלֹשָׁה", "דוֹרוֹת", "אֶחָד", "זְכָרִים", "וְאֶחָד", "נְקֵיבוֹת.", "רִבִּי", "אַבָּהוּ", "אָמַר.", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "בָּעֵי.", "מְשִׁיבִין", "דָּבָר", "שֶׁהוּא", "מַמְזֵר", "עַל", "דָּבָר", "שֶׁאֵינוֹ", "מַמְזֵר.", "רִבִּי", "חַגַּיי", "אָמַר.", "רִבִּי", "אַבָּהוּ", "בָּעֵי.", "מְשִׁיבִין", "דָּבָר", "שֶׁהוּא", "כָרֵת", "עַל", "דָּבָר", "שֶׁאֵינוֹ", "כָרֵת.", "אָמַר", "לְהוֹן", "לֹא", "כִי.", "הֲלָכָה", "אֲנִי", "אוֹמֵר", "וּמִקְרָא", "מְסַיְיעֵינִי.", "בָּנִים.", "לֹא", "בָנוֹת."]

def answer (trad lineage sanction : Bool) := trad || (lineage && sanction)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 13).take 2 = ["רִבִּי", "אַבָּהוּ"]) else
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 16).take 4 = ["רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "חֲנִינָה."]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 38).take 4 = ["רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ"]) else
  if p = «rabbi-haggai» then decide ((words.drop 51).take 2 = ["רִבִּי", "חַגַּיי"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-haggai» = true ∧
     (words.drop 2).take 7 = ["אִם", "הֲלָכָה", "נְקַבֵּל.", "אִם", "לַדִּין", "יֵשׁ", "תְּשׁוּבָה."] ∧
     (words.drop 43).take 8 = ["מְשִׁיבִין", "דָּבָר", "שֶׁהוּא", "מַמְזֵר", "עַל", "דָּבָר", "שֶׁאֵינוֹ", "מַמְזֵר."] ∧
     (words.drop 57).take 8 = ["מְשִׁיבִין", "דָּבָר", "שֶׁהוּא", "כָרֵת", "עַל", "דָּבָר", "שֶׁאֵינוֹ", "כָרֵת."]) ∧
    (answer false a b ≠ answer true a b ↔ a = false ∨ b = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (t b : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-haggai» = true ∧
     (words.drop 69).take 5 = ["הֲלָכָה", "אֲנִי", "אוֹמֵר", "וּמִקְרָא", "מְסַיְיעֵינִי."] ∧
     (words.drop 74).take 3 = ["בָּנִים.", "לֹא", "בָנוֹת."]) ∧
    (answer t true b ≠ answer t false b ↔ t = false ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases b <;> decide

end Talmud.AbbahuAndTheLimitsOfAnAnalogy
