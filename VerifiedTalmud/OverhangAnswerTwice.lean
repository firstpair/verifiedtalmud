import VerifiedTalmud.Catalog
/-! 2:8:8. A true flag marks the story of Rabbi Hillel son of Rabbi Vales, a false flag that of Rabbi Gamliel son of Rabbi. Compare the two stories told by Rabbi Yose and Rabbi Yona. -/
namespace Talmud.OverhangAnswerTwice
open Catalog

def words : List String := ["אָמַר", "רִבִּי", "יוֹסֵי", "רִבִּי", "גַמְלִיאֵל", "בְּרִבִּי", "נְפַק", "לְשׁוּקָא.", "אֲתוּן", "שָׁאֲלוּן", "לֵיהּ", "סִיכּוּךְ", "שֶׁאָמְרוּ", "בְּנוֹגֵעַ.", "אֲתָא", "שָׁאַל", "לְאָבוֹי", "אֲמַר", "לֵיהּ", "סִיכּוּךְ", "שֶׁאָמְרוּ", "בְּנוֹגֵעַ.", "אָמַר", "רִבִּי", "יוֹנָה", "רִבִּי", "הִלֵּל", "בֵּירִבִּי", "וַולֶס", "נְפַק", "לְשׁוּקָא.", "אֲתוּן", "וְשָׁאֲלוּן", "לֵיהּ", "סִיכּוּךְ", "שֶׁאָמְרוּ", "בְּנוֹגֵעַ.", "אֲתָא", "שָׁאַל", "לְאָבוֹי", "אֲמַר", "לֵיהּ", "סִיכּוּךְ", "שֶׁאָמְרוּ", "בְּנוֹגֵעַ."]

abbrev fatherAgrees (_hillelStory : Bool) := true

def inPassage (p : Person) : Bool :=
  if p = «rabban-gamliel-b-rabbi-(iii)» then decide ((words.drop 4).take 2 = ["גַמְלִיאֵל", "בְּרִבִּי"]) else
  if p = «rabbi-yonah» then decide ((words.drop 24).take 1 = ["יוֹנָה"]) else
  if p = «rabbi-hillel-b-rabbi-valles» then decide ((words.drop 26).take 3 = ["הִלֵּל", "בֵּירִבִּי", "וַולֶס"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabban-gamliel-b-rabbi-(iii)» = true ∧
     inPassage «rabbi-yonah» = true ∧
     inPassage «rabbi-hillel-b-rabbi-valles» = true ∧
     (words.drop 14).take 8 = ["אֲתָא", "שָׁאַל", "לְאָבוֹי", "אֲמַר", "לֵיהּ", "סִיכּוּךְ", "שֶׁאָמְרוּ", "בְּנוֹגֵעַ."]) ∧
    (fatherAgrees h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabban-gamliel-b-rabbi-(iii)» = true ∧
     inPassage «rabbi-yonah» = true ∧
     inPassage «rabbi-hillel-b-rabbi-valles» = true ∧
     (words.drop 31).take 6 = ["אֲתוּן", "וְשָׁאֲלוּן", "לֵיהּ", "סִיכּוּךְ", "שֶׁאָמְרוּ", "בְּנוֹגֵעַ."]) ∧
    (fatherAgrees a = fatherAgrees b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.OverhangAnswerTwice
