import VerifiedTalmud.Catalog
/-! 4:4:8. The flags record money and an earmark for a particular offering. An animal is never undesignated. The flags record money and that it was left unspecified. -/
namespace Talmud.UndesignatedMoney
open Catalog

def words : List String := ["רִבִּי", "בָּא", "בְשֵׁם", "רַב.", "מָעוֹת", "סְתוּמִין.", "אֵין", "בְּהֵמָה", "סְתוּמָה.", "אָמַר", "רַב", "שֵׁשֶׁת.", "וְתַנֵּי", "כֵן.", "יָכוֹל", "לֹא", "יֵצֵא", "בְקָרְבָּן", "אָבִיו", "בִּבְהֵמָה", "שֶׁהִפְרִישׁ", "מִן", "הַקַּלָּה", "לַחֲמוּרָה", "וּמִן", "הַחֲמוּרָה", "לַקַּלָּה", "מִן", "הַקַּלָּה", "לַקַּלָּה", "וּמִן", "הַחֲמוּרָה", "לַחֲמוּרָה.", "שֶׁכֵּן", "אֵינוֹ", "מְגַלֵּחַ", "עַל", "בְּהֵמַת", "אָבִיו", "נְזִירוּת.", "אֲבָל", "יֵצֵא", "בְקָרְבָּן", "אָבִיו", "בְּמָעוֹת", "שֶׁהִפְרִישׁ", "מִן", "הַקַּלָּה", "לַחֲמוּרָה", "וּמִן", "הַחֲמוּרָה", "לַקַּלָּה", "וּמִן", "הַקַּלָּה", "לַקַּלָּה", "וּמִן", "הַחֲמוּרָה", "לַחֲמוּרָה.", "שֶׁכֵּן", "הוּא", "מְגַלֵּחַ", "עַל", "מָעוֹת", "נְזִירוּת.", "בִּזְמַן", "שֶׁהֵן", "סְתוּמִין", "לֹא", "בִזְמַן", "שֶׁהֵן", "מְפוֹרָשִׁין.", "תִּלְמוּד", "לוֹמַר", "קָרְבָּנוֹ.", "בְּקָרְבָּנוֹ", "הוּא", "יוֹצֵא.", "אֵינוֹ", "יוֹצֵא", "בְקָרְבָּנוֹ", "שֶׁלְּאָבִיו.", "כְּשֶׁהוּא", "אֶצֶל", "הַמָּעוֹת", "הוּא", "מַזְכִּיר", "סְתוּמִין."]

abbrev undesignated (isMoney earmarked : Bool) := isMoney && !earmarked
abbrev sonUsesFathers (isMoney unspecified : Bool) := isMoney && unspecified

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abba» then decide ((words.drop 0).take 3 = ["רִבִּי", "בָּא", "בְשֵׁם"]) else
  if p = «rav» then decide ((words.drop 2).take 2 = ["בְשֵׁם", "רַב."]) else
  if p = «rav-sheshet» then decide ((words.drop 9).take 3 = ["אָמַר", "רַב", "שֵׁשֶׁת."]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-abba» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 4).take 5 = ["מָעוֹת", "סְתוּמִין.", "אֵין", "בְּהֵמָה", "סְתוּמָה."]) ∧
    (undesignated false e = false ∧ (undesignated true e = true ↔ e = false)) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (m u : Bool) :
    (inPassage «rabbi-abba» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 64).take 7 = ["בִּזְמַן", "שֶׁהֵן", "סְתוּמִין", "לֹא", "בִזְמַן", "שֶׁהֵן", "מְפוֹרָשִׁין."]) ∧
    (sonUsesFathers m u = true ↔ m = true ∧ u = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases u <;> decide

end Talmud.UndesignatedMoney
