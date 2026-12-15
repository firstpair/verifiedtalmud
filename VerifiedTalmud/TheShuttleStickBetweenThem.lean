import VerifiedTalmud.Catalog
/-! 4:4:8. The Hebrew gives the answer to Rav (רב אמר); anyone the model marks as answering is Rav. The English omits “Rav said”. The stick of a weaver’s shuttle; the first flag marks that stick, the second agreement in all other respects. -/
namespace Talmud.TheShuttleStickBetweenThem
open Catalog

def words : List String := ["מַה", "בֵינֵיהוּן.", "רַב", "אָמַר.", "שִׁיבְטָא", "דְכַרְכָדָא", "בֵינֵיהוֹן."]

abbrev answers (p : Person) : Bool := decide (p = «rav»)
abbrev differ (shuttleStick sameOtherwise : Bool) : Bool := shuttleStick && sameOtherwise

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 2).take 1 = ["רַב"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     (words.drop 2).take 1 = ["רַב"]) ∧
    (∀ p : Person, answers p = true → p = «rav») := by
  refine ⟨by decide, ?_⟩
  intro p h
  exact of_decide_eq_true h

theorem consequence (s : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 4).take 2 = ["שִׁיבְטָא", "דְכַרְכָדָא"]) ∧
    (differ true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TheShuttleStickBetweenThem
