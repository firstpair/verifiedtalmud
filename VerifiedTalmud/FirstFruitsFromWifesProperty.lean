import VerifiedTalmud.Catalog
/-! 1:5:7. Only after her death. He holds that a husband does not inherit his wife by Torah law. In her lifetime and after her death alike. -/
namespace Talmud.FirstFruitsFromWifesProperty
open Catalog

def words : List String := ["כְּתִיב", "וִשָׂמַחְתָּ", "בְּכָל", "הַטּוֹב", "אֲשֶׁר", "נָתַן", "לְךָ", "יי", "אֱלֹהֶיךָ", "וּלְבֵיתֶךָ.", "מְלַמֵּד", "שֶׁאָדָם", "מֵבִיא", "בִיכּוּרִים", "מִנִּיכְסֵי", "אִשְׁתּוֹ", "וְקוֹרֵא.", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "אָמַר", "לְאַחַר", "מִיתָה.", "הָא", "בְחַיִין", "לֹא.", "רִבִּי", "יוֹחָנָן", "אָמַר", "לֹא", "שַׁנְיָיא", "הִיא", "בְחַיִין", "הִיא", "לְאַחַר", "מִיתָה.", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "כְּדַעְתֵּיהּ.", "דְּרִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "אָמַר", "אֵין", "אָדָם", "יוֹרֵשׁ", "אֶת", "אִשְׁתּוֹ", "דְּבַר", "תּוֹרָה."]

abbrev bringsAndRecites (wifeAlive reshLakishView : Bool) : Bool := !wifeAlive || !reshLakishView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 17).take 6 = ["רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "אָמַר", "לְאַחַר"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 27).take 5 = ["רִבִּי", "יוֹחָנָן", "אָמַר", "לֹא", "שַׁנְיָיא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 17).take 10 = ["רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "אָמַר", "לְאַחַר", "מִיתָה.", "הָא", "בְחַיִין", "לֹא."]) ∧
    (bringsAndRecites false true = true ∧ bringsAndRecites true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 27).take 10 = ["רִבִּי", "יוֹחָנָן", "אָמַר", "לֹא", "שַׁנְיָיא", "הִיא", "בְחַיִין", "הִיא", "לְאַחַר", "מִיתָה."]) ∧
    (bringsAndRecites a false = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.FirstFruitsFromWifesProperty
