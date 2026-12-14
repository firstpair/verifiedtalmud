import VerifiedTalmud.Catalog
/-! 4a:12. The first flag marks that Rabbi formulated the mishna, the second that he only followed other tanna’im without holding the view himself; Rav Kahana rejects the second. Plain Rav Kahana is left unnamed until the catalog separates the Sages of that name. By Rav Kahana’s reply, Rabbi holds the anonymous ruling himself; a mishna he did not formulate is outside the claim. -/
namespace Talmud.RabbiHoldsTheAnonymousMishna
open Catalog

def words : List String := ["אמר", "רב", "אשי", "אמריתא", "לשמעתא", "קמיה", "דרב", "כהנא", "ואמר", "לי", "לא", "תימא", "רבי", "נסיב", "לה", "אליבא", "דתנאי", "וליה", "לא", "ס\"ל"]

abbrev attributesToRabbi (formulatedByRabbi followsTannaimOnly : Bool) := formulatedByRabbi && !followsTannaimOnly

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 0).take 3 = ["אמר", "רב", "אשי"]) else
  if p = «rabi» then decide ((words.drop 12).take 2 = ["רבי", "נסיב"]) else
  false

theorem textualCase  :
    (inPassage «rav-ashi» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 3).take 5 = ["אמריתא", "לשמעתא", "קמיה", "דרב", "כהנא"]) ∧
    (attributesToRabbi true true = false ∧ attributesToRabbi true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 10).take 7 = ["לא", "תימא", "רבי", "נסיב", "לה", "אליבא", "דתנאי"]) ∧
    (attributesToRabbi false t = false ∧ attributesToRabbi true false = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.RabbiHoldsTheAnonymousMishna
