import VerifiedTalmud.Catalog
/-! 3:1:3. The first flag marks animals kept in a pond or pen, the second animals still in nets or traps. Rav permits a dammed stretch of river. Treat it as an enclosure, so that only the net flag matters. -/
namespace Talmud.PondsNetsAndTraps
open Catalog

def words : List String := ["שׁוֹחְטִין", "מִן", "הַנַּגָּרִים.", "וְאִין", "שׁוֹחְטִין", "לֹא", "מִן", "הַמִּכְמוֹרוֹת", "וְלֹא", "מִן", "הַמְּצֻדוֹת.", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן", "בְּשֵׁם", "רִבִּי", "אִימִּי.", "בִּמְצַדְתָּא", "דְּשִׁיתַּיָיא.", "שְׁמוּאֵל", "אָמַר.", "צַד", "הוּא", "בְפִיטָס.", "רַב", "אָמַר.", "סוּכְרָא", "דִנְהָרָא", "שָׁרֵי.", "אָמַר", "רִבִּי", "יוּדָן.", "בָּהוּא", "דְטַסִּיס."]

abbrev allowed (pond net : Bool) := pond && !net

def inPassage (p : Person) : Bool :=
  if p = «rebbi-yose-b-rebbu-abun» then decide ((words.drop 12).take 3 = ["יוֹסֵי", "בֵּירִבִּי", "בּוּן"]) else
  if p = «rabbi-ammi» then decide ((words.drop 17).take 1 = ["אִימִּי."]) else
  if p = «shmuel-(amora)» then decide ((words.drop 20).take 1 = ["שְׁמוּאֵל"]) else
  if p = «rav» then decide ((words.drop 25).take 2 = ["רַב", "אָמַר."]) else
  if p = «rabbi-yudan» then decide ((words.drop 32).take 1 = ["יוּדָן."]) else
  false

theorem textualCase (p n : Bool) :
    (inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     inPassage «rabbi-ammi» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-yudan» = true ∧
     (words.drop 0).take 3 = ["שׁוֹחְטִין", "מִן", "הַנַּגָּרִים."] ∧
     (words.drop 3).take 8 = ["וְאִין", "שׁוֹחְטִין", "לֹא", "מִן", "הַמִּכְמוֹרוֹת", "וְלֹא", "מִן", "הַמְּצֻדוֹת."]) ∧
    (allowed p n = true ↔ p = true ∧ n = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases n <;> decide

theorem consequence (n : Bool) :
    (inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     inPassage «rabbi-ammi» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-yudan» = true ∧
     (words.drop 27).take 3 = ["סוּכְרָא", "דִנְהָרָא", "שָׁרֵי."]) ∧
    (allowed true n = !n) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.PondsNetsAndTraps
