import VerifiedTalmud.Catalog
/-! 29a:9. The flags mark that they already married and that the question is about marrying at the outset. “They may maintain them”: an existing marriage stands. Rabbi Avin is the catalog’s Rabbi Avin (Ravin). Same flags. Rabbi Avin infers that at the outset it is forbidden, so levirate betrothal is not a full acquisition even for Beit Shammai. -/
namespace Talmud.MaintainYesInitiallyNo
open Catalog

def words : List String := ["אמר", "רבי", "אבין", "אף", "אנן", "נמי", "תנינא", "בש\"א", "יקיימו", "יקיימו", "אין", "לכתחלה", "לא"]

abbrev shammaiAllows (alreadyMarried abInitio : Bool) : Bool := alreadyMarried && !abInitio

def inPassage (p : Person) : Bool :=
  if p = «rabbi-avin-(ravin)» then decide ((words.drop 0).take 3 = ["אמר", "רבי", "אבין"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-avin-(ravin)» = true ∧
     (words.drop 7).take 4 = ["בש\"א", "יקיימו", "יקיימו", "אין"]) ∧
    (shammaiAllows true false = true ∧ shammaiAllows false a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-avin-(ravin)» = true ∧
     (words.drop 11).take 2 = ["לכתחלה", "לא"]) ∧
    (shammaiAllows m true = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.MaintainYesInitiallyNo
