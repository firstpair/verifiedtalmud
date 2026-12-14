import VerifiedTalmud.Catalog
/-! 7:3:7. The flag marks the plural reading on which Rabbi Yose the Galilean relies. Rabbi Ḥanina son of Rabbi Abbahu notes that the word is written in the singular. -/
namespace Talmud.ChoirsWrittenSingular
open Catalog

def words : List String := ["מַה", "מְקַיְימִין", "רַבָּנָן", "טַעְמָא", "דְּרִבִּי", "יוֹסֵי", "הַגָּלִילִי", "בְּמַקְהֵלוֹת", "בְּכָל", "קְהִילָּה", "וּקְהִילָּה.", "אָמַר", "רִבִּי", "חֲנִינָא", "בְּרֵיהּ", "דְּרִבִּי", "אַבָּהוּ", "במקהלת", "כְּתִיב."]

abbrev perCommunity (readPlural : Bool) := readPlural

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-hagelili» then decide ((words.drop 5).take 2 = ["יוֹסֵי", "הַגָּלִילִי"]) else
  if p = «rebbi-hananiah-b-rebbi-abbahu» then decide ((words.drop 13).take 4 = ["חֲנִינָא", "בְּרֵיהּ", "דְּרִבִּי", "אַבָּהוּ"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     inPassage «rebbi-hananiah-b-rebbi-abbahu» = true ∧
     (words.drop 7).take 4 = ["בְּמַקְהֵלוֹת", "בְּכָל", "קְהִילָּה", "וּקְהִילָּה."]) ∧
    (perCommunity r = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     inPassage «rebbi-hananiah-b-rebbi-abbahu» = true ∧
     (words.drop 17).take 2 = ["במקהלת", "כְּתִיב."]) ∧
    (perCommunity false = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.ChoirsWrittenSingular
