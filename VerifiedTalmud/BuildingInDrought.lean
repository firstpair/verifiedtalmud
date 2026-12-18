import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 1:8:1–2. Count trade, building, planting, betrothal, marriage and greeting. A true flag marks building for joy. A leaning wall may be taken down and rebuilt. Shmuel’s short remark that follows is not modeled. -/
namespace Talmud.BuildingInDrought
open Catalog

def paragraph1 : List String := ["משנה:", "עָבְרוּ", "אֵילּוּ", "וְלֹא", "נַעֲנוּ", "מְמַעֲטִין", "בְּמַשָּׂא", "וּמַתָּן", "בְּבִנְיָין", "וּבִנְטִיעָה", "בְּאֵירוּסִין", "וּבְנִישּׂוּאִין", "וּבִשְׁאֵילַת", "שָׁלוֹם", "בֵּין", "אָדָם", "לַחֲבֵרוֹ", "כִּבְנֵי", "אָדָם", "הַנְּזוּפִין", "לַמָּקוֹם.", "הַיְחִידִים", "חוֹזְרִין", "וּמִתְעַנִּין", "עַד", "שֶׁיֵּצֵא", "נִיסָן.", "יָצָא", "נִיסָן", "וְיָרְדוּ", "גְשָׁמִים", "סִימַן", "קְלָלָה", "שֶׁנֶּאֱמַר", "הֲלוֹא", "קְצִיר", "חִטִּים", "הַיּוֹם."]
def paragraph2 : List String := ["הלכה:", "אָמַר", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי.", "הָדָא", "דַתְּ", "אָמַר", "בְּבִנְיָין", "שֶׁלְשִׂמְחָה.", "אֲבָל", "אִם", "הָיָה", "כוֹתְלוֹ", "גּוֹהֶה", "סוֹתְרוֹ", "וּבוֹנֶיהוּ.", "שְׁמוּאֵל", "אָמַר.", "כּוֹתְלָא", "דְגָנַאי", "בֵיהּ."]

def words : List String := paragraph1 ++ paragraph2
abbrev restricted (joyful : Bool) := joyful

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 41).take 3 = ["יְהוֹשֻׁעַ", "בֶּן", "לֵוִי."]) else
  if p = «shmuel-(amora)» then decide ((words.drop 56).take 2 = ["שְׁמוּאֵל", "אָמַר."]) else
  false


def participant (p : Person) : Bool :=
  if p = «samuel-(prophet)» then decide ((paragraph1.drop 34).take 4 = ["הֲלוֹא", "קְצִיר", "חִטִּים", "הַיּוֹם."]) else
  false

theorem textualCase (a b : Nat) :
    (participant «samuel-(prophet)» = true) ∧
    ((inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 6).take 8 = ["בְּמַשָּׂא", "וּמַתָּן", "בְּבִנְיָין", "וּבִנְטִיעָה", "בְּאֵירוּסִין", "וּבְנִישּׂוּאִין", "וּבִשְׁאֵילַת", "שָׁלוֹם"]) ∧
    (a = 3 → b = 3 → a + b = 6)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (j : Bool) :
    (participant «samuel-(prophet)» = true) ∧
    ((inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 47).take 9 = ["בְּבִנְיָין", "שֶׁלְשִׂמְחָה.", "אֲבָל", "אִם", "הָיָה", "כוֹתְלוֹ", "גּוֹהֶה", "סוֹתְרוֹ", "וּבוֹנֶיהוּ."]) ∧
    (restricted j = false ↔ j = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases j <;> decide

end Talmud.BuildingInDrought
