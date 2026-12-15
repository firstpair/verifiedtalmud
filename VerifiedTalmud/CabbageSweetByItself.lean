import VerifiedTalmud.Catalog
/-! 7:3:18. The flags mark that the cabbage tasted sweet and that its sweetness was natural. He supposed honey had been added, which would be so only if it were not natural. The flags mark that it was sweet and that no honey was put in. Both together show the former blessing of the land, the theme of the chapter’s stories. -/
namespace Talmud.CabbageSweetByItself
open Catalog

def words : List String := ["רִבִּי", "לָעְזָר", "בֵּי", "רִבִּי", "שִׁמְעוֹן", "אֲזַל", "לְחַד", "אֲתָר.", "אַיְיתוּן", "קוֹמוֹי", "כְּרוּב", "מְצַמֵּק.", "אֲמַר", "לוֹן", "סַגִּין", "דְּבַשׁ", "יְהַבְתּוּן", "בֵּיהּ.", "אָמְרִין", "לֵיהּ", "לָא", "יְהָבִינוּן", "בֵּיהּ", "מִינֵיהּ", "וּבֵיהּ", "הוּא."]

abbrev honeyAdded (tastesSweet natural : Bool) : Bool := tastesSweet && !natural
abbrev blessedLand (sweet noHoney : Bool) : Bool := sweet && noHoney

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-shimon» then decide ((words.drop 1).take 4 = ["לָעְזָר", "בֵּי", "רִבִּי", "שִׁמְעוֹן"]) else
  false

theorem textualCase (s n : Bool) :
    (inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 14).take 4 = ["סַגִּין", "דְּבַשׁ", "יְהַבְתּוּן", "בֵּיהּ."]) ∧
    (honeyAdded s n = true ↔ s = true ∧ n = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases n <;> decide

theorem consequence (s n : Bool) :
    (inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 23).take 3 = ["מִינֵיהּ", "וּבֵיהּ", "הוּא."]) ∧
    (blessedLand s n = true ↔ s = true ∧ n = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases n <;> decide

end Talmud.CabbageSweetByItself
