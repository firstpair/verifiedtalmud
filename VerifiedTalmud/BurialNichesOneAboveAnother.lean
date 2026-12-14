import VerifiedTalmud.Catalog
/-! 6:4:2. Rebbi Ḥiyya bar Joseph proposed keyhole shapes; Rebbi Joḥanan objected that not even dogs are buried so. The answer is to build inside as outside. The first flag marks niches built at the same level, the second a crossing. Building one higher and one lower removes the contact. -/
namespace Talmud.BurialNichesOneAboveAnother
open Catalog

def words : List String := ["הלכה:", "מִי", "שֶׁהָיְתָה", "דֶרֶךְ", "הָרַבִּים", "כול׳", "עַד", "סוֹף", "הַמִּשְׁנָה.", "רִבִּי", "חִיָיה", "בַּר", "יוֹסֵף", "אָמַר.", "עוֹשֶה", "אוֹתָן", "כְּמִן", "נַגָּרִין.", "אָמַר", "לֵיהּ", "רִבִּי", "יוֹחָנָן.", "וַהֲלֹא", "הַכְּלָבִים", "אֵינָן", "נִקְבָּרִין", "כֵּן.", "כֵּיצַד", "עוֹשֶׂה.", "בּוֹנֶה", "מִלְּפָנִים", "כְּבַחוּץ.", "וְאֵין", "הָעוֹבְרוֹת", "נוֹגְעוֹת", "בּוֹ.", "אֵינוֹ", "עֹבֵר.", "בָּנֵי", "חָדָא", "מִלְעֵיל", "וְחָדָא", "מִלְרַע."]

abbrev acceptableNiche (keyholeShape buildsInside : Bool) := !keyholeShape && buildsInside
abbrev crossingsMeet (sameLevel crossing : Bool) := sameLevel && crossing

def inPassage (p : Person) : Bool :=
  if p = «rav-hiyya-b-yosef» then decide ((words.drop 9).take 4 = ["רִבִּי", "חִיָיה", "בַּר", "יוֹסֵף"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 20).take 2 = ["רִבִּי", "יוֹחָנָן."]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav-hiyya-b-yosef» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 22).take 5 = ["וַהֲלֹא", "הַכְּלָבִים", "אֵינָן", "נִקְבָּרִין", "כֵּן."]) ∧
    (acceptableNiche true b = false ∧ acceptableNiche false true = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (c : Bool) :
    (inPassage «rav-hiyya-b-yosef» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 38).take 5 = ["בָּנֵי", "חָדָא", "מִלְעֵיל", "וְחָדָא", "מִלְרַע."]) ∧
    (crossingsMeet false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.BurialNichesOneAboveAnother
