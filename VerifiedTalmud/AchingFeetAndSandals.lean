import VerifiedTalmud.Catalog
/-! 2:7:6–7. The flags record arrival from the road and aching feet. They wear them on the road and remove them on reaching town. -/
namespace Talmud.AchingFeetAndSandals
open Catalog

def paragraph6 : List String := ["הוֹרֵי", "רִבִּי", "בָּא", "כְהֵין", "תַּנְיָא.", "הוֹרֵי", "רִבִּי", "אָחָא", "בְּבָא", "מִן", "הַדֶּרֶךְ", "וְהָיוּ", "רַגְלָיו", "קֵיהוֹת", "עָלָיו", "שֶׁמּוּתָּר", "לְהַרְחִיצָן", "בַּמַּיִם."]
def paragraph7 : List String := ["תַּנִּי", "אָבֵל", "וּמְנוּדֶּה", "שֶׁהָיוּ", "מְהַלְּכִין", "בַּדֶּרֶךְ", "מוּתָּרִין", "בִּנְעִילַת", "הַסַּנְדָּל.", "לִכְשֶׁיָּבוֹאוּ", "אֶל", "הָעִיר", "יַחֲלוֹצוּ.", "וְכֵן", "בְּתִשְׁעָה", "בְאַב", "וְכֵן", "בְּתַעֲנִית", "צִיבּוּר."]

def words : List String := paragraph6 ++ paragraph7
abbrev mayWashFeet (fromRoad feetAche : Bool) := fromRoad && feetAche
abbrev shod (onRoad inTown : Bool) := onRoad && !inTown

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abba» then decide ((words.drop 0).take 3 = ["הוֹרֵי", "רִבִּי", "בָּא"]) else
  if p = «rav-aha» then decide ((words.drop 5).take 3 = ["הוֹרֵי", "רִבִּי", "אָחָא"]) else
  false

theorem textualCase (r f : Bool) :
    (inPassage «rabbi-abba» = true ∧
     inPassage «rav-aha» = true ∧
     (words.drop 8).take 10 = ["בְּבָא", "מִן", "הַדֶּרֶךְ", "וְהָיוּ", "רַגְלָיו", "קֵיהוֹת", "עָלָיו", "שֶׁמּוּתָּר", "לְהַרְחִיצָן", "בַּמַּיִם."]) ∧
    (mayWashFeet r f = true ↔ r = true ∧ f = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases f <;> decide

theorem consequence (r t : Bool) :
    (inPassage «rabbi-abba» = true ∧
     inPassage «rav-aha» = true ∧
     (words.drop 24).take 7 = ["מוּתָּרִין", "בִּנְעִילַת", "הַסַּנְדָּל.", "לִכְשֶׁיָּבוֹאוּ", "אֶל", "הָעִיר", "יַחֲלוֹצוּ."]) ∧
    (shod r t = true ↔ r = true ∧ t = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases t <;> decide

end Talmud.AchingFeetAndSandals
