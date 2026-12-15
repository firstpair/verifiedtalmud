import VerifiedTalmud.Catalog
/-! 19b:6. Rabbi says any consecrated item that has no redemption is subject to misuse after misuse; the flags select his view and mark an item with no redemption. Rava; anyone the model marks as explaining the difference is he. Rabbi is Rabbi Yehuda HaNasi. -/
namespace Talmud.MisuseAfterMisuseAndWood
open Catalog

def words : List String := ["רבי", "אומר", "כל", "דבר", "שאין", "לו", "פדיון", "יש", "כו'", "היינו", "ת\"ק", "אמר", "רבא", "איכא", "בינייהו", "עצים"]

abbrev repeated (rabbiView noRedemption : Bool) : Bool := rabbiView && noRedemption
abbrev explains (p : Person) : Bool := decide (p = «rava»)

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 0).take 2 = ["רבי", "אומר"]) else
  if p = «rava» then decide ((words.drop 11).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rava» = true ∧
     (words.drop 2).take 5 = ["כל", "דבר", "שאין", "לו", "פדיון"]) ∧
    (repeated true true = true ∧ repeated r false = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    (inPassage «rabi» = true ∧
     inPassage «rava» = true ∧
     (words.drop 13).take 3 = ["איכא", "בינייהו", "עצים"]) ∧
    (∀ p : Person, explains p = true → p = «rava») := by
  refine ⟨by decide, ?_⟩
  intro p h
  exact of_decide_eq_true h

end Talmud.MisuseAfterMisuseAndWood
