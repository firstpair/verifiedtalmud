import VerifiedTalmud.Catalog
/-! 1:6:11. The first flag marks Israel’s sake, the second the Holy One, before whom there is otherwise no forgetting. The speaker Rebbi Huna is not linked; the catalog’s Huna entries are Babylonian. Micah’s “who forgives sin”, read as “forgets”, and David’s verse in Psalms, one each. -/
namespace Talmud.ForgivesSinWrittenAsForgets
open Catalog

def words : List String := ["רִבִּי", "הוּנָא", "בְשֵׁם", "רִבִּי", "אַבָּהוּ.", "הַקָּדוֹשׁ", "בָּרוּךְ", "הוּא", "אֵין", "לְפָנָיו", "שִׁכְחָה.", "כְּבְיָכוֹל", "מִפְּנֵי", "יִשְׂרָאֵל", "נַעֲשֶׂה", "שָׁכְחָן.", "שֶׁנֶּאֱמַר", "מִי", "אֵל", "כָּמוֹךָ", "נוֹשֵׂא", "עָוֹן.", "נוֹשֵׁא", "כְתִיב.", "וְדָוִד", "אָמַר", "נָשָׂאתָ", "עֲוֹן", "עַמֶּךָ."]

abbrev forgetsSin (forIsrael holyOne : Bool) := forIsrael && holyOne
abbrev verses (micah psalm : Nat) : Nat := micah + psalm

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 3).take 2 = ["רִבִּי", "אַבָּהוּ."]) else
  if p = «king-david» then decide ((words.drop 24).take 2 = ["וְדָוִד", "אָמַר"]) else
  false

theorem textualCase (h i : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «king-david» = true ∧
     (words.drop 11).take 5 = ["כְּבְיָכוֹל", "מִפְּנֵי", "יִשְׂרָאֵל", "נַעֲשֶׂה", "שָׁכְחָן."]) ∧
    (forgetsSin true true = true ∧ forgetsSin false h = false ∧ forgetsSin i false = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases i <;> decide

theorem consequence (a b : Nat) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «king-david» = true ∧
     (words.drop 16).take 13 = ["שֶׁנֶּאֱמַר", "מִי", "אֵל", "כָּמוֹךָ", "נוֹשֵׂא", "עָוֹן.", "נוֹשֵׁא", "כְתִיב.", "וְדָוִד", "אָמַר", "נָשָׂאתָ", "עֲוֹן", "עַמֶּךָ."]) ∧
    (a = 1 → b = 1 → verses a b = 2) := by
  refine ⟨by decide, ?_⟩
  unfold verses
  omega

end Talmud.ForgivesSinWrittenAsForgets
