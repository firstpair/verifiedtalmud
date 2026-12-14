import VerifiedTalmud.Catalog
/-! 3:2:5–6. The first flag selects Rav’s view. Shmuel holds that it is never nullified. The paragraph limits the Mishnah to figures without a base; with a base they are presumed to come from fragments. Rabbi Avin and the sage he cites are not linked; the English brackets Shmuel in place of Rabbi Shimon. -/
namespace Talmud.FoundIdolBrokenLimbByLimb
open Catalog

def paragraph5 : List String := ["הַמּוֹצֵא", "עֲבוֹדָה", "זָרָה.", "רַב", "אָמַר", "מְשַׁבְּרָהּ", "אֵבֶר", "אֵבֶר", "וְהִיא", "בְטֵילָה.", "וּשְׁמוּאֵל", "אָמַר.", "אֵינָהּ", "בְטֵילָה", "לְעוֹלָם."]
def paragraph6 : List String := ["רִבִּי", "אַבִּין", "בְשֵׁם", "רִבִּי", "שִׁמְעוּן.", "הָדָא", "אָמְרָה", "בְּשֶׁאֵין", "עֲלֵיהֶן", "בָּסִיס.", "אֲבָל", "יֶשׁ", "עֲלֵיהֶן", "בָּסִיס", "אֲנִי", "אוֹמֵר.", "מִן", "הַשְּׁבָרִים", "בָּאוּ."]

def words : List String := paragraph5 ++ paragraph6
abbrev nullified (ravView brokenLimbByLimb : Bool) := ravView && brokenLimbByLimb
abbrev limbFigureForbidden (handOrFoot hasBase : Bool) := handOrFoot && !hasBase

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 3).take 3 = ["רַב", "אָמַר", "מְשַׁבְּרָהּ"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 10).take 2 = ["וּשְׁמוּאֵל", "אָמַר."]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 5).take 5 = ["מְשַׁבְּרָהּ", "אֵבֶר", "אֵבֶר", "וְהִיא", "בְטֵילָה."] ∧
     (words.drop 12).take 3 = ["אֵינָהּ", "בְטֵילָה", "לְעוֹלָם."]) ∧
    (nullified v true = true ↔ v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (b : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 20).take 5 = ["הָדָא", "אָמְרָה", "בְּשֶׁאֵין", "עֲלֵיהֶן", "בָּסִיס."] ∧
     (words.drop 25).take 6 = ["אֲבָל", "יֶשׁ", "עֲלֵיהֶן", "בָּסִיס", "אֲנִי", "אוֹמֵר."]) ∧
    (limbFigureForbidden true b = true ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.FoundIdolBrokenLimbByLimb
