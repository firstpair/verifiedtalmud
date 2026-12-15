import VerifiedTalmud.Catalog
/-! 2:8:6. The answer to “who forbade the oil?” is given by Rav Jehudah. Daniel forbade it, as Daniel 1:8 says he resolved not to defile himself. -/
namespace Talmud.DanielForbadeTheOil
open Catalog

def words : List String := ["מִי", "אָסַר", "אֶת", "הַשֶּׁמֶן.", "רַב", "יְהוּדָה", "אָמַר.", "דָּנִיֵּאל", "אֲסָרוֹ.", "וַיָּשֶׂם", "דָּנִיֵּאל", "עַל", "לִבּוֹ", "וגו׳."]

abbrev reporter : Person := «rav-yehudah-b-yechezkel»
abbrev forbadeOil : Person := «daniel»

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 4).take 2 = ["רַב", "יְהוּדָה"]) else
  if p = «daniel» then decide ((words.drop 7).take 1 = ["דָּנִיֵּאל"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «daniel» = true ∧
     (words.drop 0).take 3 = ["מִי", "אָסַר", "אֶת"]) ∧
    (reporter = «rav-yehudah-b-yechezkel») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «daniel» = true ∧
     (words.drop 9).take 4 = ["וַיָּשֶׂם", "דָּנִיֵּאל", "עַל", "לִבּוֹ"]) ∧
    (forbadeOil = «daniel») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DanielForbadeTheOil
