import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 6:1:18–19. False marks the blessing over delicacies reported in Rabbi Shimon Ḥasida’s name, true the blessing over many living beings in the next report. The report names meat or an egg. Either suffices in this model. -/
namespace Talmud.DelicaciesClosingFormula
open Catalog

def paragraph18 : List String := ["עַד", "כְּדוֹן", "בַּתְּחִילָּה.", "בְּסוֹף", "רִבִּי", "יוֹנָה", "בְּשֵׁם", "רִבִּי", "שִׁמְעוֹן", "חֲסִידָא", "אֲשֶׁר", "בָּרָא", "מִינֵי", "מַעֲדָנִים", "לְעַדֵּן", "בָּהֶן", "נֶפֶשׁ", "כָּל", "חַי", "בָּרוּךְ", "אַתָּה", "יי", "עַל", "הָאָרֶץ", "וְעַל", "מַעֲדָנֶיהָ."]
def paragraph19 : List String := ["רִבִּי", "אַבָּא", "בַּר", "יַעֲקֹב", "בְּשֵׁם", "רִבִּי", "יִצְחָק", "רוּבָּא", "רִבִּי", "כְּשֶׁהָיָה", "אוֹכֵל", "בָּשָׂר", "אוֹ", "בֵיצָה", "הָיָה", "אוֹמֵר", "אֲשֶׁר", "בָּרָא", "נְפָשׁוֹת", "רַבּוֹת", "לְהַחֲיוֹת", "בָּהֶן", "נֶפֶשׁ", "כָּל", "חַי.", "בָּרוּךְ", "אַתָּה", "יי", "חַי", "הָעוֹלָמִים."]

def words : List String := paragraph18 ++ paragraph19
abbrev formula (lifeGiving : Bool) := lifeGiving
abbrev says (meat egg : Bool) := meat || egg

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-hasida» then decide ((words.drop 8).take 2 = ["שִׁמְעוֹן", "חֲסִידָא"]) else
  if p = «rabbi-yonah» then decide ((words.drop 5).take 1 = ["יוֹנָה"]) else
  if p = «rabbi-abba-b-yaakov» then decide ((words.drop 27).take 3 = ["אַבָּא", "בַּר", "יַעֲקֹב"]) else
  if p = «rabi» then decide ((words.drop 34).take 3 = ["רִבִּי", "כְּשֶׁהָיָה", "אוֹכֵל"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-shimon-hasida» = true ∧
     inPassage «rabbi-yonah» = true ∧
     inPassage «rabbi-abba-b-yaakov» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 10).take 8 = ["אֲשֶׁר", "בָּרָא", "מִינֵי", "מַעֲדָנִים", "לְעַדֵּן", "בָּהֶן", "נֶפֶשׁ", "כָּל"]) ∧
    (formula a ≠ formula b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (m e : Bool) :
    (inPassage «rabbi-shimon-hasida» = true ∧
     inPassage «rabbi-yonah» = true ∧
     inPassage «rabbi-abba-b-yaakov» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 35).take 5 = ["כְּשֶׁהָיָה", "אוֹכֵל", "בָּשָׂר", "אוֹ", "בֵיצָה"] ∧
     (words.drop 42).take 8 = ["אֲשֶׁר", "בָּרָא", "נְפָשׁוֹת", "רַבּוֹת", "לְהַחֲיוֹת", "בָּהֶן", "נֶפֶשׁ", "כָּל"]) ∧
    (says m e = false ↔ m = false ∧ e = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases e <;> decide

end Talmud.DelicaciesClosingFormula
