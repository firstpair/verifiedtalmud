import VerifiedTalmud.Catalog
/-! 4:4:6. The flags mark being on the road and being ill. Each saying covers one of them. The saying in Rabbi Yehoshua ben Levi’s name is applied to a person at home. -/
namespace Talmud.RoadAndIllnessDanger
open Catalog

def words : List String := ["רִבִּי", "שִׁמְעוֹן", "בַּר", "אַבָּא", "בְּשֵׁם", "רִבִּי", "חֲנִינָא", "כָּל", "הַדֶּרֶךְ", "בְּחֶזְקַת", "סַכָּנָה.", "רִבִּי", "יַַנַּיי", "כַּד", "הֲוָה", "נְפִיק", "לָאַכְּסֵנִיָּא", "הֲוָה", "מְפַקֵּד", "גֵּו", "בֵּיתֵיהּ.", "רִבִּי", "מָנָא", "כַּד", "הֲוָה", "אָזִיל", "מַסְחֵי", "בְּמֶרְחָץ", "שֶׁהִיא", "נִיסּוֹקֶת", "הֲוָה", "מְפַקֵּד", "גֵּו", "בֵּיתֵיהּ.", "רִבִּי", "חֲנִינָא", "בְּרֵיהּ", "דְּרִבִּי", "אַבָּהוּ", "רִבִּי", "שִׁמְעוֹן", "בַּר", "אַבָּא", "בְּשֵׁם", "רִבִּי", "יְהוֹשֶׁעַ", "בֶּן", "לֵוִי", "כָּל", "הַחוֹלִי", "בְּחֶזְקַת", "הַסַּכָּנָה."]

abbrev presumedDanger (road ill : Bool) := road || ill

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-abba» then decide ((words.drop 1).take 3 = ["שִׁמְעוֹן", "בַּר", "אַבָּא"]) else
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 6).take 1 = ["חֲנִינָא"]) else
  if p = «rabbi-yannai» then decide ((words.drop 12).take 1 = ["יַַנַּיי"]) else
  if p = «rebbi-hananiah-b-rebbi-abbahu» then decide ((words.drop 35).take 4 = ["חֲנִינָא", "בְּרֵיהּ", "דְּרִבִּי", "אַבָּהוּ"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 45).take 3 = ["יְהוֹשֶׁעַ", "בֶּן", "לֵוִי"]) else
  false

theorem textualCase (r i : Bool) :
    (inPassage «rabbi-shimon-b-abba» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabbi-yannai» = true ∧
     inPassage «rebbi-hananiah-b-rebbi-abbahu» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 7).take 4 = ["כָּל", "הַדֶּרֶךְ", "בְּחֶזְקַת", "סַכָּנָה."]) ∧
    (presumedDanger r i = true ↔ r = true ∨ i = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases i <;> decide

theorem consequence (i : Bool) :
    (inPassage «rabbi-shimon-b-abba» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabbi-yannai» = true ∧
     inPassage «rebbi-hananiah-b-rebbi-abbahu» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 48).take 4 = ["כָּל", "הַחוֹלִי", "בְּחֶזְקַת", "הַסַּכָּנָה."]) ∧
    (presumedDanger false i = i) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.RoadAndIllnessDanger
