import VerifiedTalmud.Catalog
/-! 72b:3. Separate the dispute over counted goods from the applicability of a particular prohibition. Even an item included by Rabbi Meir or Rabbi Akiva must be eligible for orla for this mixture rule to apply on that ground. For the vineyard prohibition again test suitability separately. If the item is counted, divergence depends only on the two suitability flags. The model does not assert every flag combination occurs. -/
namespace Talmud.CountedGoodsAndTwoProhibitions
open Catalog

def words : List String := ["הראוי", "לערלה", "ערלה", "הראוי", "לכלאי", "הכרם", "כלאי", "הכרם"]

def context72bp2 : List String := ["שהיה", "רבי", "מאיר", "אומר", "כל", "שדרכו", "למנות", "מקדש", "וחכמים", "אומרים", "אינו", "מקדש", "אלא", "ששה", "דברים", "בלבד", "רבי", "עקיבא", "אומר", "שבעה", "ואלו", "הן", "אגוזי", "פרך", "ורימוני", "באדן", "וחביות", "סתומות", "וחילפי", "תרדין", "וקילחי", "כרוב", "ודלעת", "יונית", "ר'", "עקיבא", "מוסיף", "אף", "ככרות", "של", "בעל", "הבית"]
def applies (counted suitable : Bool) := counted && suitable
def pairOfRules (counted tree vineyard : Bool) :=
  (applies counted tree,applies counted vineyard)
def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((context72bp2.drop 1).take 2 = ["רבי", "מאיר"]) else
  if p = «rabbi-akiva» then decide ((context72bp2.drop 16).take 2 = ["רבי", "עקיבא"]) else
  false

theorem textualCase (t v : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 0).take 3 = ["הראוי", "לערלה", "ערלה"]) ∧
    (((context72bp2.drop 10).take 6 = ["אינו", "מקדש", "אלא", "ששה", "דברים", "בלבד"] ∧ (context72bp2.drop 34).take 8 = ["ר'", "עקיבא", "מוסיף", "אף", "ככרות", "של", "בעל", "הבית"]) ∧ ((pairOfRules true t v).1 = true ↔ t = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases t <;> cases v <;> decide

theorem consequence (c t v : Bool) :
    ((words.drop 3).take 5 = ["הראוי", "לכלאי", "הכרם", "כלאי", "הכרם"]) ∧
    ((pairOfRules c t v).1 ≠ (pairOfRules c t v).2 ↔ c = true ∧ t ≠ v) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases t <;> cases v <;> decide

end Talmud.CountedGoodsAndTwoProhibitions
