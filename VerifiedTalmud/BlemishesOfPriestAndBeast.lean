import VerifiedTalmud.Catalog
/-! 43a:21–22. The flags record whether the two sources share a feature and whether the target lacks it. Both animals are themselves offered on the altar, which a priest is not, so the derivation is refuted and every verse is needed. The flags record whether the man is of Aaron’s seed and whether he resembles that seed in appearance. Rabbi Yoḥanan reads “any man of the seed of Aaron” as one equal to Aaron’s seed, so the extra blemishes of a person disqualify. -/
namespace Talmud.BlemishesOfPriestAndBeast
open Catalog

def paragraph21 : List String := ["באדם", "ותיתי", "מהנך", "מה", "להנך", "שכן", "הן", "עצמן", "קריבין", "לגבי", "מזבח", "צריכי:"]
def paragraph22 : List String := ["יתר", "עליהן", "באדם:", "מנא", "ה\"מ", "א\"ר", "יוחנן", "דאמר", "קרא", "(ויקרא", "כא,", "כא)", "כל", "איש", "אשר", "בו", "מום", "מזרע", "אהרן", "איש", "ששוה", "בזרעו", "של", "אהרן"]

def words : List String := paragraph21 ++ paragraph22
abbrev refuted (shareFeature targetLacks : Bool) := shareFeature && targetLacks
abbrev fitPriest (ofAaronsSeed resemblesSeed : Bool) := ofAaronsSeed && resemblesSeed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 18).take 1 = ["יוחנן"]) else
  false

theorem textualCase (s t : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 5).take 6 = ["שכן", "הן", "עצמן", "קריבין", "לגבי", "מזבח"]) ∧
    (refuted s t = true ↔ s = true ∧ t = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases t <;> decide

theorem consequence (a r : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 31).take 5 = ["איש", "ששוה", "בזרעו", "של", "אהרן"]) ∧
    (fitPriest a r = true ↔ a = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases r <;> decide

end Talmud.BlemishesOfPriestAndBeast
