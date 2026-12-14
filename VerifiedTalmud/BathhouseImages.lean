import VerifiedTalmud.Catalog
/-! 4:4:5. Let n be the number of images in the bathhouse and b the number broken. The report says all were broken except one. Rabbi Yose son of Rabbi Bun explains the exception by a suspicion about another Jew. -/
namespace Talmud.BathhouseImages
open Catalog

def words : List String := ["רִבִּי", "יוֹחָנָן", "אָמַר", "לְבַר", "דְּרוֹסַיי.", "חוּת", "וּתְבַר", "כָּל", "אִילֵּין", "צְלָמַיָיא", "דְּגַו", "דֵּימוֹסִיֹן.", "וּנְחַת", "וּתְבַר", "כּוּלְּהוֹן", "פָּרָא", "חַד.", "וְלָמָּה", "כֵן.", "אָמַר", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן.", "מִפְּנֵי", "שֶׁנֶּחֱשָׁד", "יִשְׂרָאֵל", "אַחֵר", "לִהְיוֹת", "מַקְטִיר", "עָלָיו."]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 1 = ["יוֹחָנָן"]) else
  if p = «rebbi-yose-b-rebbu-abun» then decide ((words.drop 21).take 3 = ["יוֹסֵי", "בֵּירִבִּי", "בּוּן."]) else
  false

theorem textualCase (b n : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     (words.drop 5).take 7 = ["חוּת", "וּתְבַר", "כָּל", "אִילֵּין", "צְלָמַיָיא", "דְּגַו", "דֵּימוֹסִיֹן."]) ∧
    (b = n → n - b = 0) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (b n : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     (words.drop 12).take 5 = ["וּנְחַת", "וּתְבַר", "כּוּלְּהוֹן", "פָּרָא", "חַד."]) ∧
    (b + 1 = n → n - b = 1) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.BathhouseImages
