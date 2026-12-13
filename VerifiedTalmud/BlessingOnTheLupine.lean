import VerifiedTalmud.Catalog
/-! 6:4:3. Rabbi Levi explains the priority of the lupine reported by Rabbi Yirmeya in Rabbi Ammi’s name. His verse repeats the word for poor with distinct pointing but identical consonants. Within the six words of the verse, the same consonantal form occurs exactly twice. It appears on either side of the word meaning “because.” -/
namespace Talmud.BlessingOnTheLupine
open Catalog

def words : List String := ["הֲדָא", "גָרִיזְמָתָה", "רִבִּי", "יִרְמְיָה", "בְּשֵׁם", "רִבִּי", "אַמִּי", "מְבָרֵךְ", "עַל", "תּוּרְמוּסָה.", "אָמַר", "רִבִּי", "לֵוִי", "עַל", "שֵׁם", "אַל", "תִּגְזוֹל", "דָּל", "כִּי", "דַל", "הוּא."]

def dalForms := [words[17]!, words[19]!]
def consonants (s : String) := s.toList.filter fun c => 1488 ≤ c.toNat && c.toNat ≤ 1514

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 2).take 2 = ["רִבִּי", "יִרְמְיָה"]) else
  if p = «rabbi-ammi» then decide ((words.drop 5).take 2 = ["רִבִּי", "אַמִּי"]) else
  if p = «rabbi-levi» then decide ((words.drop 11).take 2 = ["רִבִּי", "לֵוִי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-levi» = true ∧
     (words.drop 2).take 8 = ["רִבִּי", "יִרְמְיָה", "בְּשֵׁם", "רִבִּי", "אַמִּי", "מְבָרֵךְ", "עַל", "תּוּרְמוּסָה."] ∧
     (words.drop 10).take 11 = ["אָמַר", "רִבִּי", "לֵוִי", "עַל", "שֵׁם", "אַל", "תִּגְזוֹל", "דָּל", "כִּי", "דַל", "הוּא."]) ∧
    (words[17]? ≠ words[19]? ∧ dalForms.map consonants = ["דל".toList,"דל".toList]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-levi» = true ∧
     (words.drop 15).take 6 = ["אַל", "תִּגְזוֹל", "דָּל", "כִּי", "דַל", "הוּא."]) ∧
    (((List.range 6).filter fun i => consonants (words[i+15]!) == "דל".toList) = [2,4] ∧ consonants (words[18]!) = "כי".toList) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BlessingOnTheLupine
