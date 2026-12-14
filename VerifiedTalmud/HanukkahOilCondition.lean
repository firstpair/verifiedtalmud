import VerifiedTalmud.Catalog
/-! 11:5:13. Represent explicit coverage alone. The school of Rabbi Yannai states permission generally. Rabbi Nisa reports a permission for someone lacking ordinary oil, without explicitly forbidding other cases. Distinguish the scope of the family report from a decision on unstated cases. -/
namespace Talmud.HanukkahOilCondition
open Catalog

def words : List String := ["מַהוּ", "לְהַדְלִיק", "שֶׁמֶן", "שְׂרֵיפָה", "בַּחֲנוּכָּה.", "אָמְרִין", "דְּבֵי", "רִבִּי", "יַנַּאי", "מַדְלִיקִין", "שֶׁמֶן", "שְׂרֵיפָה", "בַּחֲנוּכָּה.", "אָמַר", "רִבִּי", "נִיסָא", "אֲנָא", "לָא", "אֲנָא", "חֲכִים", "לְאַבָּא.", "אִימָּא", "הֲוָה", "אָמְרָה", "לִי", "אָבוֹךְ", "הֲוָה", "אֲמֵר", "מִי", "שֶׁאֵין", "לוֹ", "שֶׁמֶן", "שֶׁל", "חוּלִין", "מַדְלִיק", "שֶׁמֶן", "שְׂרֵיפָה", "בַּחֲנוּכָּה."]

abbrev mentioned (source : Person) (ordinary : Bool) := decide (source = «rabbi-yannai») || !ordinary

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yannai» then decide ((words.drop 8).take 1 = ["יַנַּאי"]) else
  if p = «rebbi-nasa» then decide ((words.drop 15).take 1 = ["נִיסָא"]) else
  false

theorem textualCase (oil : Bool) :
    (inPassage «rabbi-yannai» = true ∧
     inPassage «rebbi-nasa» = true ∧
     (words.drop 5).take 8 = ["אָמְרִין", "דְּבֵי", "רִבִּי", "יַנַּאי", "מַדְלִיקִין", "שֶׁמֶן", "שְׂרֵיפָה", "בַּחֲנוּכָּה."] ∧
     (words.drop 28).take 6 = ["מִי", "שֶׁאֵין", "לוֹ", "שֶׁמֶן", "שֶׁל", "חוּלִין"]) ∧
    ((mentioned «rabbi-yannai» oil && mentioned «rebbi-nasa» oil) = true ↔ oil = false) := by
  refine ⟨by decide, ?_⟩
  cases oil <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yannai» = true ∧
     inPassage «rebbi-nasa» = true ∧
     (words.drop 21).take 7 = ["אִימָּא", "הֲוָה", "אָמְרָה", "לִי", "אָבוֹךְ", "הֲוָה", "אֲמֵר"] ∧
     (words.drop 34).take 4 = ["מַדְלִיק", "שֶׁמֶן", "שְׂרֵיפָה", "בַּחֲנוּכָּה."]) ∧
    ((mentioned «rabbi-yannai» a = mentioned «rabbi-yannai» b ∧ mentioned «rebbi-nasa» a ≠ mentioned «rebbi-nasa» b) ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.HanukkahOilCondition
