import VerifiedTalmud.Catalog
/-! 2:3:7. Record the attribution in this line. Rabbi Immi cites Rabbi Shimon ben Lakish. The catalog also has an entry spelled Rabbi Ammi. -/
namespace Talmud.GuardedCourtyardReports
open Catalog

def words : List String := ["רִבִּי", "הִילָא", "בְשֵׁם", "רִבִּי", "לָעְזָר", "כְּשֵׁם", "שֶׁהֵן", "חֲלוּקִין", "כָּאן", "כָּךְ", "חֲלוּקִין", "בַּחֲצַר", "בֵּית", "שְׁמִירָה", "דְּאָמַר", "רִבִּי", "יוֹחָנָן", "מִקַּח", "בְּחָצֵר", "בְּשַׁבָּת", "אֵינָהּ", "תּוֹרָה.", "רִבִּי", "אִימִּי", "בְשֵׁם", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "הַמְחוּוָר", "מִכּוּלָּן", "זוֹ", "חֲצַר", "בֵּית", "שְׁמִירָה."]

abbrev source (p : Person) : Option Person := if p = «rabbi-ila-jerusalem» then some «rabbi-elazar-b-pedat» else if p = «rabbi-ammi» then some «rabbi-shimon-b-lakish» else none

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ila-jerusalem» then decide ((words.drop 1).take 1 = ["הִילָא"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 4).take 1 = ["לָעְזָר"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 16).take 1 = ["יוֹחָנָן"]) else
  if p = «rabbi-ammi» then decide ((words.drop 23).take 1 = ["אִימִּי"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 26).take 3 = ["שִׁמְעוֹן", "בֶּן", "לָקִישׁ"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-ila-jerusalem» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 0).take 5 = ["רִבִּי", "הִילָא", "בְשֵׁם", "רִבִּי", "לָעְזָר"]) ∧
    (source «rabbi-ila-jerusalem» = some «rabbi-elazar-b-pedat») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-ila-jerusalem» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 22).take 7 = ["רִבִּי", "אִימִּי", "בְשֵׁם", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ"]) ∧
    (source «rabbi-ammi» = some «rabbi-shimon-b-lakish» ∧ source «rabbi-ammi» ≠ source «rabbi-ila-jerusalem») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GuardedCourtyardReports
