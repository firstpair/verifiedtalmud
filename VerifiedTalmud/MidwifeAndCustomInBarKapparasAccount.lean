import VerifiedTalmud.Catalog
/-! 18:3:5. Encode the order of replies to Bar Kappara’s servant. Stage one refers to the midwife, stage two to an available custom. Stage three denotes the final response in the story. The model describes the dialogue only. -/
namespace Talmud.MidwifeAndCustomInBarKapparasAccount
open Catalog

def words : List String := ["וְקוֹשְׁרִים", "אֶת", "הַטִּיבּוּר.", "כְּהָדָא", "אַמְתֵּיהּ", "דְּבַר", "קַפָּרָא", "נַפְקָא", "מְיַילְּדָה", "בַשַּׁבָּת.", "אֲתַת", "וּשְׁאָלַת", "לְרִבִּי.", "אֲמַר", "לָהּ.", "אֲזַלוֹן", "וּשְׁאָלוּן", "לַחַיְיתָא.", "אָמְרָה", "לֵיהּ.", "לֵיכָּא", "חַיָיא.", "אֲמַר", "לָהּ.", "זִילִי", "עִיבִידִי", "כְמִנְהָגָךְ.", "אָמְרָה", "לֵיהּ.", "לֵיכָּא", "מִנְהָג.", "אֲמַר", "לָהּ.", "אֵיזִילִי", "חַתִּיךְ.", "כְּרִבִּי", "יוֹסֵי."]

abbrev consultation (midwife custom : Bool) : Nat := if midwife then 1 else if custom then 2 else 3

def inPassage (p : Person) : Bool :=
  if p = «bar-kappara» then decide ((words.drop 5).take 2 = ["דְּבַר", "קַפָּרָא"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 35).take 2 = ["כְּרִבִּי", "יוֹסֵי."]) else
  false

theorem textualCase (m c : Bool) :
    (inPassage «bar-kappara» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 4).take 3 = ["אַמְתֵּיהּ", "דְּבַר", "קַפָּרָא"] ∧
     (words.drop 15).take 3 = ["אֲזַלוֹן", "וּשְׁאָלוּן", "לַחַיְיתָא."] ∧
     (words.drop 20).take 2 = ["לֵיכָּא", "חַיָיא."] ∧
     (words.drop 24).take 3 = ["זִילִי", "עִיבִידִי", "כְמִנְהָגָךְ."]) ∧
    (consultation m c = 2 ↔ m = false ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases c <;> decide

theorem consequence (m c : Bool) :
    (inPassage «bar-kappara» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 29).take 2 = ["לֵיכָּא", "מִנְהָג."] ∧
     (words.drop 33).take 4 = ["אֵיזִילִי", "חַתִּיךְ.", "כְּרִבִּי", "יוֹסֵי."]) ∧
    (consultation m c = 3 ↔ m = false ∧ c = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases c <;> decide

end Talmud.MidwifeAndCustomInBarKapparasAccount
