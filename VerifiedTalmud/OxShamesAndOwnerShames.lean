import VerifiedTalmud.Catalog
/-! 34b:14–16. The first flag marks shaming, the second an injury that frees a slave. The owner pays neither for his ox, though he would for himself. The first flag marks an act that carries a capital penalty, the second an injury to his own parents. A capital penalty exempts him from payment. -/
namespace Talmud.OxShamesAndOwnerShames
open Catalog

def paragraph14 : List String := ["מתני׳", "יש", "חייב", "על", "מעשה", "שורו", "ופטור", "על", "מעשה", "עצמו", "פטור", "על", "מעשה", "שורו", "וחייב", "על", "מעשה", "עצמו"]
def paragraph15 : List String := ["כיצד", "שורו", "שבייש", "פטור", "והוא", "שבייש", "חייב", "שורו", "שסימא", "את", "עין", "עבדו", "והפיל", "את", "שינו", "פטור", "והוא", "שסימא", "את", "עין", "עבדו", "והפיל", "את", "שינו", "חייב"]
def paragraph16 : List String := ["שורו", "שחבל", "באביו", "ובאמו", "חייב", "והוא", "שחבל", "באביו", "ואמו", "פטור", "שורו", "שהדליק", "את", "הגדיש", "בשבת", "חייב", "והוא", "שהדליק", "את", "הגדיש", "בשבת", "פטור", "מפני", "שהוא", "מתחייב", "בנפשו:"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
abbrev ownerLiableForOx (shaming slaveFreed : Bool) : Bool := !shaming && !slaveFreed
abbrev liableForSelf (capital parents : Bool) : Bool := !capital && !parents

theorem textualCase (f s : Bool) :
    ((words.drop 19).take 6 = ["שורו", "שבייש", "פטור", "והוא", "שבייש", "חייב"]) ∧
    (ownerLiableForOx true f = false ∧ ownerLiableForOx s true = false ∧ ownerLiableForOx false false = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases s <;> decide

theorem consequence (p : Bool) :
    ((words.drop 65).take 3 = ["מפני", "שהוא", "מתחייב"]) ∧
    (liableForSelf true p = false ∧ liableForSelf false false = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.OxShamesAndOwnerShames
