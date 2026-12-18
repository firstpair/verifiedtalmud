import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 8:2:5. Rabbi Yirmeyah extends the mutual permission to an Israelite disqualified on bodily grounds. Rabbi Yose proposes a family restriction.
MODEL: Keep the other party’s family status fixed. Compare the broad application with the stated restriction without identifying the amora Yose further.
-/
namespace Talmud.FamilyOnlyException
open Catalog

def test (v : Person) (narrow family body : Prop) := v=«rabbi-yirmeyah» ∧ (family ∨ body) ∧ (narrow → family)

def attribution5 : List String := ["רִבִּי", "חִלְקִיָּה", "רִבִּי", "סִימוֹן", "בְשֵׁם", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי.", "לֹא", "שָׁנוּ", "אֶלָּא", "פְצוּעַ", "דַּכָּא", "יִשְׂרָאֵל", "אֲבָל", "פְּצוּעַ", "דַּכָּא", "כֹהֵן", "לֹא", "בְדָא.", "תַּמָּן", "תַּנִּינָן.", "כָּל", "הָאֲסוּרִין", "לָבוֹא", "בַקָּהָל", "פְּטוּרִין", "לָבוֹא", "זֶה", "בָזֶה.", "רִבִּי", "יוּדָה", "אוֹסֵר.", "רִבִּי", "יִרְמְיָה", "אָמַר.", "כְּלָלָא", "פְּצוּעַ", "דַּכָּא", "יִשְׂרָאֵל", "מוּתָּר", "לוֹ", "לִישָּׂא", "מַמְזֶרֶת.", "אָמַר", "רִבִּי", "יוֹסֵי.", "בִּלְבַד", "פְּסוּל", "מִשְׁפָּחָה.", "הָא", "פְּסוּל", "גּוּף", "לֹא", "בְדָא.", "חֵיילֵיהּ", "דְּרִבִּי", "יוֹסֵי", "מִן", "הָדָא", "דְאָמַר", "רִבִּי", "חִלְקִיָּה", "רִבִּי", "סִימוֹן", "בְּשֵׁם", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי.", "לֹא", "שָׁנוּ", "אֶלָּא", "פְצוּעַ", "דַּכָּא", "יִשְׂרָאֵל", "אֲבָל", "פְּצוּעַ", "דַּכָּא", "כֹהֵן", "כְּמַא", "דְאַתְּ", "אָמַר", "תַּמָּן.", "אִם", "כֹּהֵן", "בָּרוּר", "הוּא", "פְּסוּל", "לוֹ", "לִישָּׂא", "גִיּוֹרֵת.", "אַף", "הָכָא", "יִשְׂרָאֵל", "בָּרוּר", "אָסוּר", "לִישָּׂא", "מַמְזֶרֶת."]

def participant (p : Person) : Bool :=
  if p = «rebbi-hilqiah» then decide ((attribution5.drop 61).take 3 = ["דְאָמַר", "רִבִּי", "חִלְקִיָּה"]) else
  if p = «rabbi-simon» then decide ((attribution5.drop 61).take 5 = ["דְאָמַר", "רִבִּי", "חִלְקִיָּה", "רִבִּי", "סִימוֹן"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((attribution5.drop 61).take 10 = ["דְאָמַר", "רִבִּי", "חִלְקִיָּה", "רִבִּי", "סִימוֹן", "בְּשֵׁם", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי."]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((attribution5.drop 31).take 2 = ["רִבִּי", "יוּדָה"]) else
  if p = «rabbi-yose-b-zevida» then decide ((attribution5.drop 45).take 3 = ["אָמַר", "רִבִּי", "יוֹסֵי."]) else
  false

theorem criterion (f b : Prop) :
    (participant «rebbi-hilqiah» = true ∧
     participant «rabbi-simon» = true ∧
     participant «rabbi-yehoshua-b-levi» = true ∧
     participant «rabbi-yehudah-b-ilai» = true ∧
     participant «rabbi-yose-b-zevida» = true) ∧
    (test «rabbi-yirmeyah» False f b ∧ ¬test «rabbi-yirmeyah» True f b ↔ b ∧ ¬f) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (f : Prop) :
    (participant «rebbi-hilqiah» = true ∧
     participant «rabbi-simon» = true ∧
     participant «rabbi-yehoshua-b-levi» = true ∧
     participant «rabbi-yehudah-b-ilai» = true ∧
     participant «rabbi-yose-b-zevida» = true) ∧
    ((∀ b : Prop, test «rabbi-yirmeyah» False f b ↔ test «rabbi-yirmeyah» True f b) ↔ f) := by
  refine ⟨by decide, ?_⟩
  constructor
  · intro h
    simpa [test] using h True
  · intro h b
    simp [test,h]

end Talmud.FamilyOnlyException
