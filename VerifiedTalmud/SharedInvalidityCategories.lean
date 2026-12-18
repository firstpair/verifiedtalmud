import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.SharedInvalidityCategories
open Catalog

/- SOURCE: Chullin 30b:6.
MODELING: Compare the two named status classifications for the cited case as distinct labels implying the same failure of validity. Do not identify the separate grounds or extend the case. -/

def akivaRule (p : Person) (neveila : Prop) (tereifa : Prop) := p=Person.akiva ∧ tereifa ∧ ¬neveila

def alternative (neveila : Prop) (tereifa : Prop) := neveila ∧ ¬tereifa

def common (neveila : Prop) (tereifa : Prop) (invalid : Prop) := (neveila ∨ tereifa) → invalid

def attribution6 : List String := ["מאי", "קמ\"ל", "תנינא", "או", "שהחליד", "את", "הסכין", "תחת", "השני", "ופסקו", "רבי", "ישבב", "אומר", "נבלה", "ר\"ע", "אומר", "טרפה"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yeshevav» then decide ((attribution6.drop 10).take 2 = ["רבי", "ישבב"]) else
  false

theorem sharedResult (neveila : Prop) (tereifa : Prop) (invalid : Prop) : (participant «rabbi-yeshevav» = true) ∧
    (common neveila tereifa invalid → (akivaRule Person.akiva neveila tereifa ∨ alternative neveila tereifa) → invalid ∧ ¬(akivaRule Person.akiva neveila tereifa ∧ alternative neveila tereifa)) := by
  refine ⟨by decide, ?_⟩
  unfold akivaRule alternative common at *
  grind

theorem invalidityInsufficient (invalid : Prop) : (participant «rabbi-yeshevav» = true) ∧
    (invalid → common True False invalid ∧ alternative True False ∧ common False True invalid ∧ akivaRule Person.akiva False True) := by
  refine ⟨by decide, ?_⟩
  unfold akivaRule alternative common at *
  grind

end Talmud.SharedInvalidityCategories
