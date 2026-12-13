import VerifiedTalmud.Catalog
/-! 3:1:5. For an otherwise qualifying claim, Rabbi Akiva’s reported view makes the fine the orphan’s own. A personal award requires both this view and the father’s absence at the outset. The two tests agree when the claim first arose in the father’s lifetime. The later death discussed in the passage is distinct from orphanhood at the outset. -/
namespace Talmud.AkivaAndAnOrphansClaim
open Catalog

def words : List String := ["אָמַר", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "חֲנִינָא.", "הָאוֹנֵס", "וְהַמְפַתֶּה", "אֶת", "הַיְּתוֹמָה", "פָּטוּר.", "אָמַר", "רִבִּי", "בָּא", "בַּר", "מָמָל.", "מַחֲלוֹקֶת", "כְּרִבִּי", "יוֹסֵי", "הַגָּלִילִי.", "בְּרַם", "כְּרִבִּי", "עֲקִיבָה", "יֵשׁ", "לָהּ", "קְנָס", "וּקְנָסָהּ", "שֶׁלְּעַצְמָהּ.", "אָמַר", "רִבִּי", "יוֹסֵי.", "מַתְנִיתָא", "אָמְרָה", "פְּחוּתוֹת", "מִבְּנוֹת", "שָׁלֹשׁ", "שָׁנִים", "וְיוֹם", "אֶחָד.", "וְלֹא", "כִיתוֹמָה", "הִיא.", "וְהָתַנֵּי.", "תַּחַת", "אֲשֶׁר", "עִינָּהּ.", "לְרַבּוֹת", "אֶת", "הַיְתוֹמָה", "לִקְנָס.", "דִּבְרֵי", "רִבִּי", "יוֹסֵי", "הַגָּלִילִי.", "אָמַר", "רִבִּי", "אַחַי.", "תִּיפְתָּר", "שֶׁבָּא", "עָלֶיהָ", "עַד", "שֶׁלֹּא", "מֵת", "אָבִיהָ", "וּמֵת", "אָבִיהָ.", "כְּבָר", "נִרְאֶה", "לִיתֵּן", "לְאָבִיהָ."]

def awarded (akiva fatherAlive : Bool) := fatherAlive || akiva
def personal (akiva fatherAlive : Bool) := awarded akiva fatherAlive && !fatherAlive

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 20).take 2 = ["כְּרִבִּי", "עֲקִיבָה"]) else
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 1).take 4 = ["רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "חֲנִינָא."]) else
  false

theorem textualCase (a f : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 5).take 5 = ["הָאוֹנֵס", "וְהַמְפַתֶּה", "אֶת", "הַיְּתוֹמָה", "פָּטוּר."] ∧
     (words.drop 19).take 8 = ["בְּרַם", "כְּרִבִּי", "עֲקִיבָה", "יֵשׁ", "לָהּ", "קְנָס", "וּקְנָסָהּ", "שֶׁלְּעַצְמָהּ."]) ∧
    (personal a f = true ↔ a = true ∧ f = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases f <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 19).take 8 = ["בְּרַם", "כְּרִבִּי", "עֲקִיבָה", "יֵשׁ", "לָהּ", "קְנָס", "וּקְנָסָהּ", "שֶׁלְּעַצְמָהּ."] ∧
     (words.drop 65).take 4 = ["כְּבָר", "נִרְאֶה", "לִיתֵּן", "לְאָבִיהָ."]) ∧
    (awarded true f = awarded false f ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.AkivaAndAnOrphansClaim
