import VerifiedTalmud.Catalog
/-! 4:5:5–6. A true flag marks a Torah reading and a false flag a reading from the Prophets. Reish Lakish’s reason concerns rolling a Torah scroll in public. The ruling differs only across the two kinds of reading. -/
namespace Talmud.SkippingInScroll
open Catalog

def paragraph5 : List String := ["מְדַלְּגִין", "בַּנָּבִיא", "וְאֵין", "מְדַלְּגִין", "בַּתּוֹרָה.", "מְדַלְּגִין", "בַּנָּבִיא.", "אֵין", "מְדַלְּגִין", "מִנָּבִיא", "לְנָבִיא.", "וּבְנָבִיא", "שֶׁלְשְׁנֵים", "עָשָׂר", "מוֹתָּר."]
def paragraph6 : List String := ["אֵין", "מְדַלְּגִין", "בַּתּוֹרָה.", "רִבִּי", "יִרְמְיָה", "בְשֵׁם", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ.", "שֶׁאֵין", "גּוֹלִים", "סֵפֶר", "תּוֹרָה", "בָּרַבִּים.", "רִבִּי", "יוֹסֵה", "בָעֵי.", "הַגַּע", "עַצְמָךְ", "שֶׁהָיְתָה", "פָרָשָׁה", "קְטַנָּה.", "אָמַר", "לֵיהּ.", "כְּדֵי", "שֶׁיַּשְׁמִעוּ", "אֶת", "יִשְׂרָאֵל", "הַתּוֹרָה", "עַל", "סֶדֶר.", "וְהָא", "תַנִּינָן.", "קוֹרֵא", "אַחֲרֵי", "מוֹת", "וְאַךְ", "בֶּעָשׂוֹר.", "שַׁנְיָיא", "הִיא.", "שֶׁהוּא", "סִדְרוֹ", "שֶׁל", "יוֹם.", "תֵּדַע", "לָךְ.", "דְּאָמַר", "רִבִּי", "שְִׁמְעוֹן", "בֶּן", "לָקִישׁ.", "בְּכָל", "מָקוֹם", "אֵינוֹ", "קוֹרֵא", "עַל", "פֶּה.", "וְהָכָא", "קוֹרֵא", "עַל", "פֶּה.", "רִבִּי", "יוֹסֵה", "מְפַקֵּד", "לְבַר", "עוּלָּא", "חַזְּנָא", "דִכְנִישְׁתָּא", "דְּבַבְלָיָיא.", "כַּד", "דְּהִיא", "הָדָא", "אוֹרִיָיא", "תְּהַוֵּי", "גְוִילָא", "אֲחוֹרֵי", "פָרוֹכְתָא.", "כַּד", "דְּאִיּנּוּן", "תַּרְתֵּיי", "תִּי", "מְיַיבֵּל", "חָדָא", "[וּמַיְיתֵי", "חָדָא]."]

def words : List String := paragraph5 ++ paragraph6
abbrev maySkip (torah : Bool) := !torah

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 19).take 1 = ["יִרְמְיָה"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 22).take 3 = ["שִׁמְעוֹן", "בֶּן", "לָקִישׁ."]) else
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 30).take 2 = ["רִבִּי", "יוֹסֵה"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 0).take 5 = ["מְדַלְּגִין", "בַּנָּבִיא", "וְאֵין", "מְדַלְּגִין", "בַּתּוֹרָה."]) ∧
    (maySkip t = true ↔ t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 25).take 5 = ["שֶׁאֵין", "גּוֹלִים", "סֵפֶר", "תּוֹרָה", "בָּרַבִּים."]) ∧
    (maySkip a ≠ maySkip b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.SkippingInScroll
