import VerifiedTalmud.Catalog
/-! 6:2:6. At the top of the palm, as part of the tree. It was a cluster of unripe dates. Ripe fruit is paid for as ripe fruit, as Rabbi Shimon says in the Mishna. -/
namespace Talmud.AssessedOnThePalm
open Catalog

def words : List String := ["חַד", "בַּר", "נַשׁ", "גָּנַב", "חָדָא", "כְפוּנֵי.", "אָתָא", "עוֹבְדָא", "קוֹמֵי", "שְׁמוּאֵל.", "אָמַר", "לֵיהּ.", "זִיל", "שַׁיימָה", "לֵיהּ", "בְּרֵישׁ", "דִּיקְלָא.", "אָמַר", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן.", "כְּבָשָׁה", "דַאֲהִינִי", "הֲוָה."]

abbrev assessOnTree (ripe : Bool) (clusters : Nat) : Bool := !ripe && 0 < clusters

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 8).take 2 = ["קוֹמֵי", "שְׁמוּאֵל."]) else
  if p = «rebbi-yose-b-rebbu-abun» then decide ((words.drop 18).take 4 = ["רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן."]) else
  false

theorem textualCase  :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     (words.drop 12).take 5 = ["זִיל", "שַׁיימָה", "לֵיהּ", "בְּרֵישׁ", "דִּיקְלָא."]) ∧
    (assessOnTree false 1 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     (words.drop 22).take 3 = ["כְּבָשָׁה", "דַאֲהִינִי", "הֲוָה."]) ∧
    (assessOnTree false 1 = true ∧ assessOnTree true 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AssessedOnThePalm
