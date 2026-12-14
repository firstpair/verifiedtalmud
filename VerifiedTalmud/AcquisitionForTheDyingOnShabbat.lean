import VerifiedTalmud.Catalog
/-! 156b:6. The flags mark a person on his deathbed and an ordinary trade. Rabbi Levi allows it even on Shabbat. The flags mark Rabbi Eliezer’s rule that a dying man’s gift needs an act and the man’s request. The act is made not to follow Rabbi Eliezer but lest the dying man, seeing his wish ignored, lose his mind. -/
namespace Talmud.AcquisitionForTheDyingOnShabbat
open Catalog

def words : List String := ["אמר", "רבי", "לוי", "קונין", "קנין", "משכיב", "מרע", "אפי'", "בשבת", "ולא", "לחוש", "לדברי", "ר'", "אליעזר", "אלא", "שמא", "תטרוף", "דעתו", "עליו:"]

abbrev allowedOnShabbat (deathbed ordinaryTrade : Bool) := deathbed || !ordinaryTrade
abbrev dueToDistress (giftNeedsAct requested : Bool) := !giftNeedsAct && requested

def inPassage (p : Person) : Bool :=
  if p = «rabbi-levi» then decide ((words.drop 0).take 3 = ["אמר", "רבי", "לוי"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 13).take 2 = ["אליעזר", "אלא"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbi-levi» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 3).take 4 = ["קונין", "קנין", "משכיב", "מרע"]) ∧
    (allowedOnShabbat true t = true ∧ allowedOnShabbat false true = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (g : Bool) :
    (inPassage «rabbi-levi» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 14).take 4 = ["אלא", "שמא", "תטרוף", "דעתו"]) ∧
    (dueToDistress false true = true ∧ dueToDistress g false = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.AcquisitionForTheDyingOnShabbat
