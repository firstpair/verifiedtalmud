import VerifiedTalmud.Catalog
/-! 1:1:32. Remedy 2 is compulsion, 1 is public shaming in the synagogue, 0 nothing. Before Rebbi Yannai’s challenge Rebbi Jonathan only had the son shamed; after he retracted, a refusing son is forced. Rebbi Jonathan here is the Amora, colleague of Rebbi Yannai. After retracting, Rebbi Jonathan fixed the rule as a tradition in his own name; Rebbi Yose bar Abun wishes all traditions were as clear. A refusing son is compelled once the rule is fixed. -/
namespace Talmud.CompellingTheSonToFeedHisFather
open Catalog

def words : List String := ["רִבִּי", "יוֹנָתָן", "וְרִבִּי", "יַנַּאי", "הֲווֹ", "יְתִיבִין", "אֲתָא", "חַד", "בַּר", "נַשׁ", "וּנְשַׁק", "רִיגְלוֹי", "דְּרִבִּי", "יוֹנָתָן.", "אֲמַר", "לֵיהּ", "רִבִּי", "יַנַּיי", "מַה", "טִיבוּ", "הֲוָה", "שְׁלִים", "לָךְ", "מִן", "יוֹמוֹי", "אֲמַר", "לֵיהּ", "חַד", "זְמָן", "אֲתָא", "קְבָל", "לִי", "עַל", "בְּרֵיהּ", "דִּיזוֹנִינֵיהּ", "וַאֲמְרִית", "לֵיהּ", "אֵיזִיל", "צוֹר", "כְּנִישְׁתָּא", "עֲלוֹי", "וּבְזִיתֵיהּ.", "אֲמַר", "לֵיהּ", "וְלָמָּה", "לָא", "כְפִיתִינֵיהּ.", "אֲמַר", "לֵיהּ", "וְכוֹפִין", "לֵיהּ.", "אֵמַר", "לֵיהּ", "וַאֲדַיִין", "אַתְּ", "לְזוּ.", "חָזַר", "בֵּיהּ", "רִבִּי", "יוֹנָתָן", "וְקָבְעָהּ", "שְׁמוּעָה", "מִן", "שְׁמֵיהּ.", "אֲתָא", "רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא", "רִבִּי", "שְׁמוּאֵל", "בַּר", "נַחְמָן", "בְּשֵׁם", "רִבִּי", "יוֹנָתָן", "שֶׁכּוֹפִין", "אֶת", "הַבֶּן", "לָזוּן", "אֶת", "הָאָב.", "אָמַר", "רִבִּי", "יוֹסֵי", "בֵּי", "רִבִּי", "בּוּן", "הַלִּוַאי", "הֲווֹן", "כָּל", "שְׁמוּעָתָא", "בְּרִירִין", "לִי", "כְּהָדָא", "שֶׁכּוֹפִין", "אֶת", "הַבֶּן", "לָזוּן", "אֶת", "הָאָב."]

abbrev courtRemedy (retracted refuses : Bool) : Nat := if refuses then (if retracted then 2 else 1) else 0
abbrev tradent : Person := «rabbi-yonatan»

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yonatan» then decide ((words.drop 0).take 2 = ["רִבִּי", "יוֹנָתָן"]) else
  if p = «rabbi-yannai» then decide ((words.drop 16).take 2 = ["רִבִּי", "יַנַּיי"]) else
  if p = «rabbi-yaakov-b-acha» then decide ((words.drop 65).take 4 = ["רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא"]) else
  if p = «rabbi-shmuel-b-nahmani» then decide ((words.drop 69).take 4 = ["רִבִּי", "שְׁמוּאֵל", "בַּר", "נַחְמָן"]) else
  if p = «rebbi-yose-b-rebbu-abun» then decide ((words.drop 83).take 5 = ["רִבִּי", "יוֹסֵי", "בֵּי", "רִבִּי", "בּוּן"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-yonatan» = true ∧
     inPassage «rabbi-yannai» = true ∧
     inPassage «rabbi-yaakov-b-acha» = true ∧
     inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     (words.drop 49).take 1 = ["וְכוֹפִין"]) ∧
    (courtRemedy r true = 2 ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    (inPassage «rabbi-yonatan» = true ∧
     inPassage «rabbi-yannai» = true ∧
     inPassage «rabbi-yaakov-b-acha» = true ∧
     inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     (words.drop 76).take 5 = ["שֶׁכּוֹפִין", "אֶת", "הַבֶּן", "לָזוּן", "אֶת"]) ∧
    (tradent = «rabbi-yonatan» ∧ courtRemedy true true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CompellingTheSonToFeedHisFather
