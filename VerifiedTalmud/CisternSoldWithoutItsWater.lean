import VerifiedTalmud.Catalog
/-! 79b:7. Rava says the mishna that includes the water is an individual opinion; flags: the ruling follows Rabbi Natan, the cistern was sold. Rabbi Natan (the Babylonian Tanna) says one who sold a cistern sold its water, against the first tanna of the baraita. -/
namespace Talmud.CisternSoldWithoutItsWater
open Catalog

def words : List String := ["ודין", "הדיוט", "לא", "והתנן", "מכר", "בור", "מכר", "מימיו", "אמר", "רבא", "מתני'", "יחידאה", "היא", "דתניא", "מכר", "בור", "לא", "מכר", "מימיו", "ר'", "נתן", "אומר", "מכר", "בור", "מכר", "מימיו:"]

abbrev waterSold (followsNatan soldCistern : Bool) : Bool := soldCistern && followsNatan

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 9).take 1 = ["רבא"]) else
  if p = «rabbi-natan-habavli» then decide ((words.drop 20).take 1 = ["נתן"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 13).take 6 = ["דתניא", "מכר", "בור", "לא", "מכר", "מימיו"]) ∧
    (waterSold false a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 20).take 5 = ["נתן", "אומר", "מכר", "בור", "מכר"]) ∧
    (waterSold true true = true ∧ waterSold false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CisternSoldWithoutItsWater
