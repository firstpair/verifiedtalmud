import VerifiedTalmud.Catalog
/-! 9:4:2. The flags mark a stone able to kill and that it killed one person. He asks about a deadly stone that killed one person and broke another’s vessels, a case of capital liability; whether the vessels are paid is left as his question. Ḥizqiah of the Jerusalem Talmud is taken as Ḥizkiya son of Rabbi Ḥiyya. In the second the stone was not able to kill, so even though it killed there is no capital case; the model records only this difference between the two questions. -/
namespace Talmud.DeadlyStoneAndBrokenVessels
open Catalog

def words : List String := ["הלכה:", "נִתְכַּוֵון", "לְהַכּוֹתוֹ", "עַל", "מָתְנָיו", "כול׳.", "חִזְקִיָּה", "שָׁאַל.", "זָרַק", "אֶת", "הָאֶבֶן", "וְהָיָה", "בָהּ", "כְּדֵי", "לְהָמִית.", "הֵמִית", "אֶת", "זֶה", "וְשִׁיבֵּר", "אֶת", "כֵּלָיו", "שֶׁלָּזֶה.", "בָּזֶה", "חִידֵּשׁ", "הַכָּתוּב", "וּבָזֶה", "לֹא", "חִידֵּשׁ.", "חִזְקִיָּה", "שְׁאִיל.", "זָרַק", "אֶת", "הָאֶבֶן", "וְלֹא", "הָיָה", "בָהּ", "כְּדֵי", "לְהָמִית.", "הֵמִית", "אֶת", "זֶה", "וְשִׁיבֵּר", "אֶת", "כֵּלָיו", "שֶׁלָּזֶה.", "בָּזֶה", "חִידֵּשׁ", "הַכָּתוּב", "וּבָזֶה", "לֹא", "חִידֵּשׁ."]

abbrev capitalCase (deadlyStone killedOne : Bool) : Bool := deadlyStone && killedOne

def inPassage (p : Person) : Bool :=
  if p = «hizkiyah-b-hiyya» then decide ((words.drop 6).take 2 = ["חִזְקִיָּה", "שָׁאַל."]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     (words.drop 8).take 7 = ["זָרַק", "אֶת", "הָאֶבֶן", "וְהָיָה", "בָהּ", "כְּדֵי", "לְהָמִית."]) ∧
    (capitalCase true true = true ∧ capitalCase b false = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (k : Bool) :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     (words.drop 33).take 5 = ["וְלֹא", "הָיָה", "בָהּ", "כְּדֵי", "לְהָמִית."]) ∧
    (capitalCase false k = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.DeadlyStoneAndBrokenVessels
