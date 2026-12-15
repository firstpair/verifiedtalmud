import VerifiedTalmud.Catalog
/-! 20a:1–2. Level 0 is non-sacred food and 1 teruma. Non-sacred food prepared in the purity of the sacred gets no separate level of its own. The first view treats it like non-sacred food, Rabbi Elazar son of Rabbi Tzadok like teruma (he is left unnamed: the catalog’s two entries cannot be told apart). -/
namespace Talmud.NonSacredInPurityOfTheSacred
open Catalog

def paragraph1 : List String := ["מדלא", "קתני", "בהו", "מעלה"]
def paragraph2 : List String := ["ודלמא", "האי", "דלא", "קתני", "בהו", "מעלה", "דאי", "דמו", "לתרומה", "הא", "תני", "תרומה", "ואי", "דמו", "לחולין", "הא", "תני", "לחולין", "(דתנן)", "חולין", "שנעשו", "על", "טהרת", "הקודש", "הרי", "הן", "כחולין", "ר'", "אלעזר", "ברבי", "צדוק", "אומר", "הרי", "הן", "כתרומה"]

def words : List String := paragraph1 ++ paragraph2
abbrev level (followsElazarBTzadok : Bool) : Nat := if followsElazarBTzadok then 1 else 0
abbrev distinctLevel (lvl : Nat) : Bool := lvl ≥ 2

theorem textualCase  :
    ((words.drop 0).take 4 = ["מדלא", "קתני", "בהו", "מעלה"]) ∧
    (distinctLevel (level false) = false ∧ distinctLevel (level true) = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 36).take 3 = ["הרי", "הן", "כתרומה"]) ∧
    (level true = 1 ∧ level false = 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NonSacredInPurityOfTheSacred
