import VerifiedTalmud.Catalog
/-! 3:9:6–7. Requests: 0 rain to fill cisterns, 1 rain of goodwill. Results: 1 a raging storm, which Samuel taught fell as from a water-skin; 2 normal rain. JT Samuel is taken as the Amora Shmuel. That the Temple Mount was roofed, a stoa within a stoa; the flags mark fleeing there and doing so because of rain. -/
namespace Talmud.RainLikeAPouringWaterSkin
open Catalog

def paragraph6 : List String := ["אָמַר", "לֹא", "כָךְ", "שָׁאַלְתִּי", "אֶלָּא", "גִּשְׁמֵי", "בוֹרוֹת", "שִׁיחִין", "וּמְעָרוֹת.", "יָרְדוּ", "בְּזַעַף.", "תַּנֵּי", "שֵׁמוּאֵל.", "כְּמִפִּי", "הַנּוֹד."]
def paragraph7 : List String := ["אָמַר", "לֹא", "כָךְ", "שָׁאַלְתִּי", "אֶלָּא", "גִּשְׁמֵי", "רָצוֹן", "בְּרָכָה", "וּנְדָבָה.", "יָרְדוּ", "כְתִקְנָן", "עַד", "שֶׁעָלוּ", "יִשְׂרָאֵל", "מִירוּשָׁלַיִם", "לְהַר", "הַבַּיִת", "מִפְּנֵי", "הַגְּשָׁמִים.", "הָדָא", "אָמְרָה.", "הַר", "הַבַּיִת", "מְקוּרֶה", "הָיָה.", "וְתַנֵּי", "כֵן.", "אַסְטָיו", "לִפְנִים", "מִסְּטָיו", "הָיָה."]

def words : List String := paragraph6 ++ paragraph7
abbrev rainKind (request : Nat) : Nat := if request = 0 then 1 else 2
abbrev roofed (fledToTempleMount : Bool) (fromRain : Bool) : Bool := fledToTempleMount && fromRain

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 12).take 1 = ["שֵׁמוּאֵל."]) else
  false

theorem textualCase  :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 11).take 4 = ["תַּנֵּי", "שֵׁמוּאֵל.", "כְּמִפִּי", "הַנּוֹד."]) ∧
    (rainKind 0 = 1 ∧ rainKind 1 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 34).take 6 = ["הָדָא", "אָמְרָה.", "הַר", "הַבַּיִת", "מְקוּרֶה", "הָיָה."]) ∧
    (roofed true true = true ∧ roofed f false = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.RainLikeAPouringWaterSkin
