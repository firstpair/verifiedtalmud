import VerifiedTalmud.Catalog
/-! 4:3:4–5. The flags mark a blemish and a priest who is otherwise qualified. Rebbi Simeon ben Laqish asks; Rebbi Joḥanan answers that they were qualified. The flags mark the mishna and Rebbi Abbahu’s reading in Rebbi Joḥanan’s name: ani wahu, please save. -/
namespace Talmud.BlemishedBetweenHallAndAltar
open Catalog

def paragraph4 : List String := ["תַּנֵּי.", "וּבַעֲלֵי", "מוּמִין.", "רִבִּי", "שִׁמְעוֹן", "בֵּן", "לָקִישׁ", "בְּעָא", "קוֹמֵי", "רִבִּי", "יוֹחָנָן.", "בַּעֲלֵי", "מוּמִין", "נִכְנָסִין", "בֵּין", "הָאוּלָם", "וְלַמִּזְבֵּחַ.", "אָמַר", "לֵיהּ.", "כְּשֵׁירִים", "הָיוּ."]
def paragraph5 : List String := ["רִבִּי", "אַבָּהוּ", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "כֵּינִי", "מַתְנִיתָא.", "אֲנִי", "וָהוּ", "הוֹשִׁיעָה", "נָּא.", "[אֲנִי", "וָהוּא", "הוֹשִׁיעָה", "נָּא]."]

def words : List String := paragraph4 ++ paragraph5
abbrev mayEnter (blemished fit : Bool) := !blemished || fit
abbrev aniVahu (mishnah abbahuReading : Bool) := mishnah && abbahuReading

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 3).take 4 = ["רִבִּי", "שִׁמְעוֹן", "בֵּן", "לָקִישׁ"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 8).take 3 = ["קוֹמֵי", "רִבִּי", "יוֹחָנָן."]) else
  if p = «rabbi-abahu» then decide ((words.drop 21).take 3 = ["רִבִּי", "אַבָּהוּ", "בְשֵׁם"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 11).take 6 = ["בַּעֲלֵי", "מוּמִין", "נִכְנָסִין", "בֵּין", "הָאוּלָם", "וְלַמִּזְבֵּחַ."]) ∧
    (mayEnter true true = true ∧ mayEnter false f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 28).take 4 = ["אֲנִי", "וָהוּ", "הוֹשִׁיעָה", "נָּא."]) ∧
    (aniVahu true true = true ∧ aniVahu m false = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.BlemishedBetweenHallAndAltar
