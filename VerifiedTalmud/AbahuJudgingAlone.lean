import VerifiedTalmud.Catalog
/-! 1:1:14. A true flag means the litigants accepted him. Rabbi Abbahu answers his students that coming before him counts as acceptance. The model keeps the rule for the other case. -/
namespace Talmud.AbahuJudgingAlone
open Catalog

def words : List String := ["רִבִּי", "אַבָּהוּ", "הֲוָה", "יְתִיב", "דַּיָין", "בִּכְנִישְׁתָּא", "מְדַרְתָּא", "דְקַיסָרִין", "לְגַרְמֵיהּ.", "אָמְרִין", "לֵיהּ", "תַּלְמִידוֹי.", "וְלָא", "כֵן", "אַלְפָּן", "רִבִּי.", "אַל", "תְּהֵא", "דָן", "יְחִידִי.", "אֲמַר", "לוֹן.", "כֵּיוָן", "דְּאַתּון", "חֲמוּ", "לִי", "יְתִיב", "דַּיָין", "לְגַרְמִי", "וַאֲתוֹן", "לְגַבַּיי", "כְּמִי", "שֶׁקִּיבְּלוּ", "עֲלֵיהֶן.", "וְתַנֵּי", "כֵן.", "בַּמֶּה", "דְבָרִים", "אֲמוּרִים.", "בִּזְמַן", "שֶׁלֹּא", "קִיבְּלוּ", "עֲלֵיהֶן.", "אֲבָל", "אִם", "קִיבְּלוּ", "עֲלֵיהֶן", "דָּן", "אֲפִילוּ", "יְחִידִי."]

abbrev mayJudgeAlone (accepted : Bool) := accepted

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 1).take 1 = ["אַבָּהוּ"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     (words.drop 39).take 4 = ["בִּזְמַן", "שֶׁלֹּא", "קִיבְּלוּ", "עֲלֵיהֶן."] ∧
     (words.drop 43).take 7 = ["אֲבָל", "אִם", "קִיבְּלוּ", "עֲלֵיהֶן", "דָּן", "אֲפִילוּ", "יְחִידִי."]) ∧
    (mayJudgeAlone a = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     (words.drop 16).take 4 = ["אַל", "תְּהֵא", "דָן", "יְחִידִי."]) ∧
    (mayJudgeAlone false = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.AbahuJudgingAlone
