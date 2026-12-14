import VerifiedTalmud.Catalog
/-! 2:10:2. The first flag records that the pit was there first; the second is false for the Rabbis. The second flag is true for Rabbi Yosei, for whom trees settle the world as pits do. -/
namespace Talmud.PitsAndTreesSettleTheWorld
open Catalog

def words : List String := ["הלכה:", "מַרְחִיקִין", "אֵֶת", "הָאִילָן", "כול׳.", "לֹא", "יִטַּע", "אָדָם", "כול׳.", "רִבִּי", "יַעֲקֹב", "בַּר", "אִידִי", "בְשֵׁם", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי.", "טַעֲמוֹן", "דְּרַבָּנִין.", "מִפְּנֵי", "שֶׁיִּישׁוּב", "הָעוֹלָם", "בַּבּוֹרוֹת.", "שִׁמְעוֹן", "בַּר", "וָוה", "אָמַר", "בְּשֵׁם", "רִבִּי", "יוֹחָנָן.", "כָּךְ", "מֵשִׁיב", "רִבִּי", "יוֹסֵי", "לַחֲכָמִים.", "כְּמָה", "דְאִית", "לְכוֹן", "יִישׁוּב", "הָעוֹלָם", "בַּבּוֹרוֹת", "אוּף", "אֲנָא", "אִית", "לִי", "יִישׁוּב", "הָעוֹלָם", "בָּאִילָנוֹת."]

abbrev mustCut (pitCameFirst yose : Bool) := pitCameFirst && !yose

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yaakov-b-idi» then decide ((words.drop 9).take 4 = ["רִבִּי", "יַעֲקֹב", "בַּר", "אִידִי"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 14).take 4 = ["רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי."]) else
  if p = «rabbi-shimon-b-abba» then decide ((words.drop 24).take 3 = ["שִׁמְעוֹן", "בַּר", "וָוה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 29).take 2 = ["רִבִּי", "יוֹחָנָן."]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 32).take 3 = ["מֵשִׁיב", "רִבִּי", "יוֹסֵי"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-yaakov-b-idi» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-shimon-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 20).take 3 = ["מִפְּנֵי", "שֶׁיִּישׁוּב", "הָעוֹלָם"]) ∧
    (mustCut p false = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-yaakov-b-idi» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-shimon-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 42).take 6 = ["אוּף", "אֲנָא", "אִית", "לִי", "יִישׁוּב", "הָעוֹלָם"]) ∧
    (mustCut p true = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.PitsAndTreesSettleTheWorld
