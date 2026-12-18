import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 56a:8–10. The suggested comparison favors the bird on priesthood. The objection also requires matching the sheep on its utensil requirement. A special exclusion needs a live inference and no independent exclusion. The bird fails the first test. Even granting an inference for Passover, the derivation attributed to Rabbi Eliezer ben Yaakov defeats the second. -/
namespace Talmud.TheBirdAndTheNorthernRequirement
open Catalog

def paragraph8 : List String := ["אלא", "אותו", "בצפון", "ואין", "בן", "עוף", "בצפון", "סלקא", "דעתך", "אמינא", "ליתי", "בק\"ו", "מבן", "צאן", "ומה", "בן", "צאן", "שלא", "קבע", "לו", "כהן", "קבע", "לו", "צפון", "בן", "עוף", "שקבע", "לו", "כהן", "אינו", "דין", "שנקבע", "לו", "צפון"]
def paragraph9 : List String := ["מה", "לבן", "צאן", "שכן", "קבע", "לו", "כלי"]
def paragraph10 : List String := ["אלא", "אותו", "בצפון", "ואין", "פסח", "בצפון", "פסח", "מדר\"א", "בן", "יעקב", "נפקא"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev transfer1279 (priest tool : Bool) := priest = true ∧ tool = true
abbrev needed1279 (inference alternative : Bool) := inference = true ∧ alternative = false

def inPassage (p : Person) : Bool :=
  if p = «eliezer-ben-yaakov-menachot-56a» then decide ((words.drop 48).take 3 = ["מדר\"א", "בן", "יעקב"]) else
  false

theorem textualCase  :
    (inPassage «eliezer-ben-yaakov-menachot-56a» = true ∧
     (words.drop 24).take 10 = ["בן", "עוף", "שקבע", "לו", "כהן", "אינו", "דין", "שנקבע", "לו", "צפון"] ∧
     (words.drop 34).take 7 = ["מה", "לבן", "צאן", "שכן", "קבע", "לו", "כלי"]) ∧
    (transfer1279 true true ∧ ¬ transfer1279 true false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «eliezer-ben-yaakov-menachot-56a» = true ∧
     (words.drop 41).take 11 = ["אלא", "אותו", "בצפון", "ואין", "פסח", "בצפון", "פסח", "מדר\"א", "בן", "יעקב", "נפקא"]) ∧
    (¬ needed1279 false false ∧ ¬ needed1279 true true ∧ needed1279 true false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheBirdAndTheNorthernRequirement
