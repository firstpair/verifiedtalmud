import VerifiedTalmud.Catalog
/-! 72b:21–22. The first flag marks a case where the time for the mitzva is pressing, the second an act done for a mitzva. Rabbi Yehoshua exempts where the time pressed, so that ruling does not reach a case without such pressure. There too the time was pressing, so without pressing time the exemption does not follow. Rabbi Yehoshua is the Tanna Rabbi Yehoshua ben Ḥananya. -/
namespace Talmud.RabbiYehoshuaAndPressingTime
open Catalog

def paragraph21 : List String := ["ואלא", "רבי", "יהושע", "דזבחים", "דילמא", "התם", "נמי", "זמנו", "בהול"]
def paragraph22 : List String := ["ואלא", "כרבי", "יהושע", "דתינוקות", "התם", "נמי", "זמנו", "בהול"]

def words : List String := paragraph21 ++ paragraph22
abbrev exemptLikeYehoshua (pressingTime mitzvaIntent : Bool) : Bool := mitzvaIntent && pressingTime

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 2).take 1 = ["יהושע"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 0).take 4 = ["ואלא", "רבי", "יהושע", "דזבחים"]) ∧
    (exemptLikeYehoshua true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 9).take 4 = ["ואלא", "כרבי", "יהושע", "דתינוקות"]) ∧
    (exemptLikeYehoshua false m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.RabbiYehoshuaAndPressingTime
