import VerifiedTalmud.Catalog
/-! 1:5:6–7. The first flag marks saplings dispersed over the field and the second Samuel’s view. Rebbi Abbahu, in Rebbi Yose bar Ḥanina’s name, sets the rule for dispersed saplings. Samuel applies the rule even to saplings in a row; without his view a row gets only what it needs. The Talmud answers that dispersed saplings fill the field, while a row stands in one place. -/
namespace Talmud.ReedFieldLikeGrainField
open Catalog

def paragraph6 : List String := ["שְׂדֵה", "קָנִים", "נִידּוֹנוֹת", "כִּשְׂדֵה", "תְבוּאָה.", "רִבִּי", "אַבָּהוּ", "בְשֵׁם", "רִבִּי", "יוֹסֵה", "בַּר", "חֲנִינָה", "בְּסָאתִים", "שָׁנוּ."]
def paragraph7 : List String := ["לֵית", "הָדָא", "פְלִיגָא", "עַל", "שְׁמוּאֵל", "דִּשְׁמוּאֵל", "אָמַר", "בַּעֲשׂוּיִין", "שׁוּרָה.", "תַּמָּן", "עַל", "יְדֵי", "שֶׁהֵן", "מְפוּזָּרוֹת", "בְּתוֹךְ", "בֵּית", "סְאָה", "אַתְּ", "רוֹאֶה", "אוֹתָהּ", "כְּאִילּוּ", "מְלֵאָה", "בְּרַם", "הָכָא", "כּוּלָּן", "נְתוּנִין", "בְּמָקוֹם", "אֶחָד."]

def words : List String := paragraph6 ++ paragraph7
abbrev ploughWhole (dispersed samuelView : Bool) := dispersed || samuelView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 5).take 3 = ["רִבִּי", "אַבָּהוּ", "בְשֵׁם"]) else
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 8).take 4 = ["רִבִּי", "יוֹסֵה", "בַּר", "חֲנִינָה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 19).take 1 = ["דִּשְׁמוּאֵל"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 5 = ["שְׂדֵה", "קָנִים", "נִידּוֹנוֹת", "כִּשְׂדֵה", "תְבוּאָה."]) ∧
    (ploughWhole true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 19).take 4 = ["דִּשְׁמוּאֵל", "אָמַר", "בַּעֲשׂוּיִין", "שׁוּרָה."]) ∧
    (ploughWhole false s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ReedFieldLikeGrainField
