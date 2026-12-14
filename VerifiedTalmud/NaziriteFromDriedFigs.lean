import VerifiedTalmud.Catalog
/-! 2:1:1. Schools are numbered 0 for the House of Shammai and 1 for the House of Hillel; the flag says the vow names dried figs. The House of Shammai say he is a nazir, the House of Hillel that he is not. The first flag says the ruling follows the House of Shammai, the second that he said “they are qorban for me”. Rabbi Yehuda reports that even the House of Shammai bound him only when he used that expression. -/
namespace Talmud.NaziriteFromDriedFigs
open Catalog

def words : List String := ["משנה:", "הֲרֵינִי", "נָזִיר", "מִן", "הַגְּרוֹגְרוֹת", "וּמִן", "הַדְּבֵילָה", "בֵּית", "שַׁמַּאי", "אוֹמְרִים", "נָזִיר", "וּבֵית", "הִלֵּל", "אוֹמְרִים", "אֵינוֹ", "נָזִיר.", "אָמַר", "רִבִּי", "יְהוּדָה", "אַף", "כְּשֶׁאָמְרוּ", "בֵית", "שַׁמַּאי", "לֹא", "אָמְרוּ", "אֶלָּא", "בְאוֹמֵר", "הֲרֵי", "הֵן", "עָלַי", "קָרְבָּן."]

abbrev isNazir (school : Nat) (fromFigs : Bool) : Bool := school = 0 && fromFigs
abbrev boundByShammai (shammai saidQorban : Bool) : Bool := shammai && saidQorban

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 16).take 3 = ["אָמַר", "רִבִּי", "יְהוּדָה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 7).take 8 = ["בֵּית", "שַׁמַּאי", "אוֹמְרִים", "נָזִיר", "וּבֵית", "הִלֵּל", "אוֹמְרִים", "אֵינוֹ"]) ∧
    (isNazir 0 true = true ∧ isNazir 1 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s q : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 23).take 7 = ["לֹא", "אָמְרוּ", "אֶלָּא", "בְאוֹמֵר", "הֲרֵי", "הֵן", "עָלַי"]) ∧
    (boundByShammai s q = true ↔ s = true ∧ q = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases q <;> decide

end Talmud.NaziriteFromDriedFigs
