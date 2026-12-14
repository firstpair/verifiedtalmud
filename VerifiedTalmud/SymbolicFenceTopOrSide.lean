import VerifiedTalmud.Catalog
/-! 1:1:12. The first flag says the rule covers a fence placed on top; then it works in either position. Rabbi Yona reports the question of Rav Hoshaya, who is not linked. Then a fence on top does not work, and Rabbi Ḥaggai’s statement falls. The rabbis of Caesarea answer in the name of Rabbi Yirmeya. -/
namespace Talmud.SymbolicFenceTopOrSide
open Catalog

def words : List String := ["רִבִּי", "יוֹנָה", "אָמַר.", "רַב", "הוֹשַׁעְיָה", "בָעֵי.", "הָדָא", "פֵיאָה", "מָה", "אַתָּ", "אָמְרָת.", "מִלְּמַעֲלָן.", "מִן", "הַצָּד.", "אִין", "תֵּימַר.", "מִלְּמַעֲלָן.", "כָּל", "שֶׁכֵּן", "מִן", "הַצָּד.", "אִין", "תֵּימַר.", "מִן", "הַצָּד.", "הָא", "מִלְּמַעֲלָן", "לֹא.", "אִין", "תֵּימַר.", "מִלְּמַעֲלָן.", "יְאוּת", "אָמַר", "רִבִּי", "חַגַּיי.", "אִין", "תֵּימַר.", "מִן", "הַצָּד.", "לֹא", "אָמַר", "רִבִּי", "חַגַּיי", "כְּלוּם.", "רַבָּנִן", "דְּקַיְסָרִין", "בְּשֵׁם", "רִבִּי", "יִרְמְיָה.", "תִּיפְתָּר", "בְּעֲשׂוּיִין", "כְּמִין", "דִּקְרִים."]

abbrev effective (ruleCoversTop placedOnTop : Bool) : Bool := ruleCoversTop || !placedOnTop

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yonah» then decide ((words.drop 0).take 3 = ["רִבִּי", "יוֹנָה", "אָמַר."]) else
  if p = «rabbi-haggai» then decide ((words.drop 31).take 4 = ["יְאוּת", "אָמַר", "רִבִּי", "חַגַּיי."]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 46).take 3 = ["בְּשֵׁם", "רִבִּי", "יִרְמְיָה."]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-yonah» = true ∧
     inPassage «rabbi-haggai» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 14).take 7 = ["אִין", "תֵּימַר.", "מִלְּמַעֲלָן.", "כָּל", "שֶׁכֵּן", "מִן", "הַצָּד."]) ∧
    (effective true p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence  :
    (inPassage «rabbi-yonah» = true ∧
     inPassage «rabbi-haggai» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 21).take 7 = ["אִין", "תֵּימַר.", "מִן", "הַצָּד.", "הָא", "מִלְּמַעֲלָן", "לֹא."]) ∧
    (effective false true = false ∧ effective false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SymbolicFenceTopOrSide
