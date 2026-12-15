import VerifiedTalmud.Catalog
/-! 87a:1. One reading applies the oath to a wife who became steward of the property during her husband’s lifetime. The first flag marks a steward, the second a wife who admits partial payment; either one swears. Rav Naḥman reports in the name of Rabbah bar Avuha that the oath refers to a woman who admits that part of her marriage contract was paid. The flag marks such a reduced contract. -/
namespace Talmud.StewardWifeAndTheReducedContract
open Catalog

def words : List String := ["על", "אפוטרופיא", "שנעשית", "בחיי", "בעלה", "ר\"נ", "אמר", "רבה", "בר", "אבוה", "על", "הפוגמת", "כתובתה"]

abbrev swears (steward reduced : Bool) : Bool := steward || reduced
abbrev explains (p : Person) (reduced : Bool) : Bool := decide (p = «rabbah-b-avuha») && reduced

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-avuha» then decide ((words.drop 7).take 3 = ["רבה", "בר", "אבוה"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbah-b-avuha» = true ∧
     (words.drop 0).take 5 = ["על", "אפוטרופיא", "שנעשית", "בחיי", "בעלה"]) ∧
    (swears true r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbah-b-avuha» = true ∧
     (words.drop 6).take 7 = ["אמר", "רבה", "בר", "אבוה", "על", "הפוגמת", "כתובתה"]) ∧
    (explains «rabbah-b-avuha» r = r ∧ swears false r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.StewardWifeAndTheReducedContract
