import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 4:6:1–2. For vows made before the seventh year, distinguish a general benefit vow from a food vow. Simeon ben Yaqim explains the entry restriction by possible lingering. Track field entry first and eating second, subject only to this vow. -/
namespace Talmud.FieldEntryAndOverhangingFruit
open Catalog

def paragraph1 : List String := ["משנה:", "הַמּוּדָּר", "הֲנָיָיה", "מֵחֲבֵירוֹ", "לִפְנֵי", "שְׁבִיעִית", "לֹא", "יוֹרֵד", "לְתוֹךְ", "שָׂדֵהוּ", "וְאֵינוֹ", "אוֹכֵל", "מִן", "הַנּוֹטוֹת.", "וּבַשְּׁבִיעִית", "לֹא", "יוֹרֵד", "לְתוֹךְ", "שָׂדֵהוּ", "אֲבָל", "אוֹכֵל", "הוּא", "מִן", "הַנּוֹטוֹת.", "נָדַר", "הֵימֶינּוּ", "מַאֲכָל", "לִפְנֵי", "שְׁבִיעִית", "יוֹרֵד", "בְּתוֹךְ", "שָׂדֵהוּ", "וְאֵינוֹ", "אוֹכֵל", "מִן", "הַפֵּירוֹת.", "וּבַשְּׁבִיעִית", "יוֹרֵד", "וְאוֹכֵל."]
def paragraph2 : List String := ["הלכה:", "הַמּוּדָּר", "הֲנָיָיה", "מֵחֲבֵירוֹ", "לִפְנֵי", "שְׁבִיעִית", "כול׳.", "וְיֵרֵד.", "כִּדְאָמַר", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "יָקִים.", "שֶׁלֹּא", "יִשְׁהֶה."]

def words : List String := paragraph1 ++ paragraph2
abbrev permissions (general seventh : Bool) := (!general,seventh)

def inPassage (p : Person) : Bool :=
  if p = «rebbi-simeon-b-yaqim» then decide ((words.drop 48).take 4 = ["רִבִּי", "שִׁמְעוֹן", "בֶּן", "יָקִים."]) else
  false

theorem textualCase (g s : Bool) :
    (inPassage «rebbi-simeon-b-yaqim» = true ∧
     (words.drop 4).take 10 = ["לִפְנֵי", "שְׁבִיעִית", "לֹא", "יוֹרֵד", "לְתוֹךְ", "שָׂדֵהוּ", "וְאֵינוֹ", "אוֹכֵל", "מִן", "הַנּוֹטוֹת."] ∧
     (words.drop 14).take 10 = ["וּבַשְּׁבִיעִית", "לֹא", "יוֹרֵד", "לְתוֹךְ", "שָׂדֵהוּ", "אֲבָל", "אוֹכֵל", "הוּא", "מִן", "הַנּוֹטוֹת."] ∧
     (words.drop 47).take 7 = ["כִּדְאָמַר", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "יָקִים.", "שֶׁלֹּא", "יִשְׁהֶה."]) ∧
    (permissions g s = (false,true) ↔ g = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rebbi-simeon-b-yaqim» = true ∧
     (words.drop 24).take 15 = ["נָדַר", "הֵימֶינּוּ", "מַאֲכָל", "לִפְנֵי", "שְׁבִיעִית", "יוֹרֵד", "בְּתוֹךְ", "שָׂדֵהוּ", "וְאֵינוֹ", "אוֹכֵל", "מִן", "הַפֵּירוֹת.", "וּבַשְּׁבִיעִית", "יוֹרֵד", "וְאוֹכֵל."]) ∧
    (permissions false s = (true,s)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.FieldEntryAndOverhangingFruit
