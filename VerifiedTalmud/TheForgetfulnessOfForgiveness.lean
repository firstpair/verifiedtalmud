import VerifiedTalmud.Catalog
/-! 10:1:7. The flags mark a sin of Israel and a matter before God. There is no forgetting before Him, but for Israel’s sake He becomes, as it were, forgetful. Rebbi Huna is the Jerusalem Talmud Amora רבי חונה, written here רבי הונא. Rebbi Huna transmits it from Rebbi Abbahu, and David’s verse “You forgot (נשאת) the sin of Your people” is cited in support. -/
namespace Talmud.TheForgetfulnessOfForgiveness
open Catalog

def words : List String := ["רִבִּי", "הוּנָא", "בְשֵׁם", "רִבִּי", "אַבָּהוּ.", "הַקָּדוֹשׁ", "בָּרוּךְ", "הוּא", "אֵין", "לְפָנָיו", "שִׁכְחָה.", "כְּבְיָכוֹל", "הָא", "בִשְׁבִיל", "יִשְׂרָאֵל", "נַעֲשֶׂה", "שָׁכְחָן.", "מַה", "טַעַם.", "נוֹשֵׂא", "עָוֹן.", "נוֹשֵׁא", "כְתִיב.", "וְכֵן", "דָּוִד", "אָמַר", "נָשָׂאתָ", "עֲוֹן", "עַמֶּךָ", "כִּסִּיתָ", "כָל", "חַטָּאתָם", "סֶלָה."]

abbrev forgets (sinOfIsrael beforeGod : Bool) : Bool := sinOfIsrael && beforeGod
abbrev tellers : List Person := [«rebbi-huna», «rabbi-abahu»]

def inPassage (p : Person) : Bool :=
  if p = «rebbi-huna» then decide ((words.drop 0).take 2 = ["רִבִּי", "הוּנָא"]) else
  if p = «rabbi-abahu» then decide ((words.drop 3).take 2 = ["רִבִּי", "אַבָּהוּ."]) else
  if p = «king-david» then decide ((words.drop 24).take 1 = ["דָּוִד"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rebbi-huna» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «king-david» = true ∧
     (words.drop 11).take 5 = ["כְּבְיָכוֹל", "הָא", "בִשְׁבִיל", "יִשְׂרָאֵל", "נַעֲשֶׂה"]) ∧
    (forgets false g = false ∧ forgets true true = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence  :
    (inPassage «rebbi-huna» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «king-david» = true ∧
     (words.drop 23).take 6 = ["וְכֵן", "דָּוִד", "אָמַר", "נָשָׂאתָ", "עֲוֹן", "עַמֶּךָ"]) ∧
    (tellers.length = 2 ∧ tellers.getLast? = some «rabbi-abahu» ∧ forgets true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheForgetfulnessOfForgiveness
