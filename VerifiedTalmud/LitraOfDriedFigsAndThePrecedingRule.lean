import VerifiedTalmud.Catalog
/-! 72b:5. Code whether each Amora can explain the ruling without a further answer. It is easy for Reish Lakish; for Rabbi Yoḥanan a further answer is needed. The flag marks attributing the ruling to the Tanna of the litra of dried figs. With that attribution the ruling is explained for Rabbi Yoḥanan as well. -/
namespace Talmud.LitraOfDriedFigsAndThePrecedingRule
open Catalog

def words : List String := ["הניחא", "לריש", "לקיש", "אלא", "לרבי", "יוחנן", "מאי", "איכא", "למימר", "אמר", "רב", "פפא", "האי", "תנא", "תנא", "דליטרא", "קציעות", "הוא", "דאמר"]

abbrev explained (p : Person) (litraTanna : Bool) : Bool := if p = «rabbi-shimon-b-lakish» then true else litraTanna

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 1).take 2 = ["לריש", "לקיש"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 4).take 3 = ["לרבי", "יוחנן", "מאי"]) else
  if p = «rav-pappa» then decide ((words.drop 9).take 3 = ["אמר", "רב", "פפא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 0).take 3 = ["הניחא", "לריש", "לקיש"]) ∧
    (explained «rabbi-shimon-b-lakish» false = true ∧ explained «rabbi-yochanan-b-napacha» false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 14).take 4 = ["תנא", "דליטרא", "קציעות", "הוא"]) ∧
    (explained «rabbi-yochanan-b-napacha» true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LitraOfDriedFigsAndThePrecedingRule
