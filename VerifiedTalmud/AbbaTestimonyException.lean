import VerifiedTalmud.Catalog
/-! 16:3:6. Compare only the two liquids in the closing exchange. The earlier reference to Daniel is a separate illustration, not a participant in the disagreement. Assume the choice is limited to the two liquids named in this exchange. Both positions refuse exactly in the water case. -/
namespace Talmud.AbbaTestimonyException
open Catalog

def words : List String := ["מתניתין.", "אֲפִילוּ", "רָאוּהוּ", "מְגוּיָיד.", "אֲנִי", "אוֹמֵר.", "בְּחֶרֶב", "מְלוּבֶּנֶת", "נִכְוָוה", "וְחָיָה.", "וְצָלוּב", "עַל", "הַצְּלִיבָה.", "אוֹמֵר", "אֲנִי.", "מַטְרוֹנָא", "עָבְרָה", "עָלָיו", "וּפְדָאָתוֹ.", "וְהַחַיָּה", "אוֹכֶלֶת", "בּוֹ.", "אֲנִי", "אוֹמֵר.", "נִתְרָחֲמוּ", "עָלָיו", "מִן", "הַשָּׁמַיִם.", "נָפַל", "לְבוֹר", "אֲרָיוֹת", "אֵין", "מֵעִידִין", "עָלָיו.", "אוֹמֵר", "אֲנִי.", "נַעֲשֶׂה", "לוֹ", "נִיסִּים", "כְּדָנִיֵּאל.", "נָפַל", "לְכִבְשָׁן", "הָאֵשׁ", "אֵין", "מֵעִידִין", "עָלָיו.", "אוֹמֵר", "אֲנִי.", "נַעֲשֶׂה", "לוֹ", "נִיסִּין", "כַּחֲנַנְיָה", "מִישָׁאֵל", "וַעֲזַרְיָה.", "נָפַל", "לְבוֹר", "מָלֵא", "נְחָשִׁים", "וְעַקְרַבִּים", "אֵין", "מֵעִידִין", "עָלָיו.", "רִבִּי", "יְהוּדָה", "בֶּן", "בָּבָא", "אוֹמֵר.", "אוֹמֵר", "אֲנִי.", "חַבָּר", "הָיָה.", "נָפַל", "לְיוֹרֶה", "בֵּין", "שֶׁל", "מַיִם", "וּבֵין", "שֶׁל", "שֶׁמֶן", "אֵין", "מֵעִידִין", "עָלָיו.", "רִבִּי", "אַבָּא", "אָמַר.", "שֶׁל", "שֶׁמֶן", "מֵעִידִין", "עָלָיו.", "שֶׁל", "מַיִם", "אֵין", "מֵעִידִין", "עָלָיו."]

abbrev accepts (later oil : Bool) := later = true ∧ oil = true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abba» then decide ((words.drop 83).take 1 = ["אַבָּא"]) else
  if p = «daniel» then decide ((words.drop 39).take 1 = ["כְּדָנִיֵּאל."]) else
  false

theorem textualCase (oil : Bool) :
    (inPassage «rabbi-abba» = true ∧
     inPassage «daniel» = true ∧
     (words.drop 73).take 9 = ["בֵּין", "שֶׁל", "מַיִם", "וּבֵין", "שֶׁל", "שֶׁמֶן", "אֵין", "מֵעִידִין", "עָלָיו."] ∧
     (words.drop 82).take 3 = ["רִבִּי", "אַבָּא", "אָמַר."] ∧
     (words.drop 85).take 4 = ["שֶׁל", "שֶׁמֶן", "מֵעִידִין", "עָלָיו."]) ∧
    ((accepts true oil ∧ ¬ accepts false oil) ↔ oil = true) := by
  refine ⟨by decide, ?_⟩
  cases oil <;> decide

theorem consequence (oil : Bool) :
    (inPassage «rabbi-abba» = true ∧
     inPassage «daniel» = true ∧
     (words.drop 82).take 3 = ["רִבִּי", "אַבָּא", "אָמַר."] ∧
     (words.drop 89).take 5 = ["שֶׁל", "מַיִם", "אֵין", "מֵעִידִין", "עָלָיו."]) ∧
    ((¬ accepts false oil ∧ ¬ accepts true oil) ↔ oil = false) := by
  refine ⟨by decide, ?_⟩
  cases oil <;> decide

end Talmud.AbbaTestimonyException
