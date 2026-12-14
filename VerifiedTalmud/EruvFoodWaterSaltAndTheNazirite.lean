import VerifiedTalmud.Catalog
/-! 26b:17–19. The first flag marks food, the second water or salt; any food except water and salt. The flags mark food fit for someone, food fit for him, and Sumakhos’s view. The first tanna accepts food fit for anyone; Sumakhos requires non-sacred food the person himself may eat. -/
namespace Talmud.EruvFoodWaterSaltAndTheNazirite
open Catalog

def paragraph17 : List String := ["מתני׳", "בכל", "מערבין", "ומשתתפין", "חוץ", "מן", "המים", "ומן", "המלח"]
def paragraph18 : List String := ["והכל", "ניקח", "בכסף", "מעשר", "חוץ", "מן", "המים", "ומן", "המלח", "הנודר", "מן", "המזון", "מותר", "(במלח", "ובמים)"]
def paragraph19 : List String := ["מערבין", "לנזיר", "ביין", "ולישראל", "בתרומה", "סומכוס", "אומר", "בחולין"]

def words : List String := paragraph17 ++ paragraph18 ++ paragraph19
abbrev eruvFood (isFood waterOrSalt : Bool) : Bool := isFood && !waterOrSalt
abbrev eruvFor (fitForSomeone fitForHim followsSumakhos : Bool) : Bool := if followsSumakhos then fitForHim else fitForSomeone

def inPassage (p : Person) : Bool :=
  if p = «sumkhos» then decide ((words.drop 29).take 1 = ["סומכוס"]) else
  false

theorem textualCase  :
    (inPassage «sumkhos» = true ∧
     (words.drop 1).take 3 = ["בכל", "מערבין", "ומשתתפין"]) ∧
    (eruvFood true false = true ∧ eruvFood true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «sumkhos» = true ∧
     (words.drop 24).take 5 = ["מערבין", "לנזיר", "ביין", "ולישראל", "בתרומה"]) ∧
    (eruvFor true false false = true ∧ eruvFor true false true = false ∧ eruvFor true true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EruvFoodWaterSaltAndTheNazirite
