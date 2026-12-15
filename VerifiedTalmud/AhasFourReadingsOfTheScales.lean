import VerifiedTalmud.Catalog
/-! 3:5:11. The list follows scales, balances, justice and the divine designation in order. One identifier represents a common purse. This concerns the source of reward and leaves the amounts unspecified. -/
namespace Talmud.AhasFourReadingsOfTheScales
open Catalog

def words : List String := ["דָּרַשׁ", "רִבִּי", "אָחָא.", "פֶּלֶס", "וּמֹאזְנֵי", "מִשְׁפָּט", "לַיי", "מַעֲשֵׂהוּ", "כָּל", "אַבְנֵי", "כִיס.", "פֶּלֶס", "זֶה", "הַמִּקְרָא.", "מֹאזְנֵי", "זֶה", "הַמִּשְׁנָה.", "מִשְׁפָּט", "זֶה", "הַתַּלְמוּד.", "לַיי", "זֶה", "הַתּוֹסֶפֶת.", "מַעֲשֵׂהוּ", "כָּל", "אַבְנֵי", "כִיס.", "כּוּלְּהֶם", "נוֹטְלִין", "שְׂכָרָן", "מִכִּיס", "אֶחָד."]

inductive Study where | scripture | mishnah | talmud | additions deriving DecidableEq
abbrev readings := [Study.scripture,.mishnah,.talmud,.additions]
abbrev purse (_s : Study) := 1

def inPassage (p : Person) : Bool :=
  if p = «rav-aha» then decide ((words.drop 1).take 2 = ["רִבִּי", "אָחָא."]) else
  false

theorem textualCase  :
    (inPassage «rav-aha» = true ∧
     (words.drop 11).take 12 = ["פֶּלֶס", "זֶה", "הַמִּקְרָא.", "מֹאזְנֵי", "זֶה", "הַמִּשְׁנָה.", "מִשְׁפָּט", "זֶה", "הַתַּלְמוּד.", "לַיי", "זֶה", "הַתּוֹסֶפֶת."]) ∧
    (readings.take 2 = [.scripture,.mishnah] ∧ readings.drop 2 = [.talmud,.additions] ∧ readings.Nodup) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-aha» = true ∧
     (words.drop 27).take 5 = ["כּוּלְּהֶם", "נוֹטְלִין", "שְׂכָרָן", "מִכִּיס", "אֶחָד."]) ∧
    ((readings.map purse).eraseDups = [1]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AhasFourReadingsOfTheScales
