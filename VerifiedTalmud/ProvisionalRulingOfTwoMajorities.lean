import VerifiedTalmud.Catalog
/-! 15b:4. The flag marks a provisional ruling. He said two majorities were required only provisionally; normally one suffices. One Sage taught the ruling in the name of Rav and the other did not; for one majority the needed count is 1, not 2. -/
namespace Talmud.ProvisionalRulingOfTwoMajorities
open Catalog

def words : List String := ["ולרב", "חנן", "בר", "רבא", "דאמר", "הוראת", "שעה", "היתה", "קשיא", "הא", "מאן", "דמתני", "הא", "לא", "מתני", "הא"]

abbrev majoritiesNeeded (provisional : Bool) : Nat := if provisional then 2 else 1

def inPassage (p : Person) : Bool :=
  if p = «rav-hanan-b-rabbah» then decide ((words.drop 0).take 4 = ["ולרב", "חנן", "בר", "רבא"]) else
  false

theorem textualCase  :
    (inPassage «rav-hanan-b-rabbah» = true ∧
     (words.drop 4).take 4 = ["דאמר", "הוראת", "שעה", "היתה"]) ∧
    (majoritiesNeeded true = 2 ∧ majoritiesNeeded false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-hanan-b-rabbah» = true ∧
     (words.drop 9).take 6 = ["הא", "מאן", "דמתני", "הא", "לא", "מתני"]) ∧
    (majoritiesNeeded false < majoritiesNeeded true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ProvisionalRulingOfTwoMajorities
