import VerifiedTalmud.Catalog
/-! 75a:15–17. Relations 0–3 are wife’s mother, wife’s daughter, wife’s daughter’s daughter, wife’s son’s daughter; 4 is an unrelated woman. Lewdness here and there extends it to the granddaughters. The same analogy treats the male line like the female line, so both granddaughters count. -/
namespace Talmud.LewdnessAndTheMalesLikeFemales
open Catalog

def paragraph15 : List String := ["מנהני", "מילי", "דת\"ר", "(ויקרא", "כ,", "יד)", "איש", "אשר", "יקח", "את", "אשה", "ואת", "אמה", "אין", "לי", "אלא", "אשה", "ואמה", "בת", "אשה", "ובת", "בתה", "ובת", "בנה", "מנין"]
def paragraph16 : List String := ["נאמר", "כאן", "זמה", "ונאמר", "להלן", "זמה", "מה", "להלן", "בתה", "ובת", "בתה", "ובת", "בנה", "אף", "כאן", "בתה", "ובת", "בתה", "ובת", "בנה"]
def paragraph17 : List String := ["מנין", "לעשות", "זכרים", "כנקבות", "נאמר", "כאן", "זמה", "ונאמר", "להלן", "זמה", "מה", "להלן", "זכרים", "כנקבות", "אף", "כאן", "זכרים", "כנקבות"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17
abbrev burned (relation : Nat) : Bool := decide (relation ≤ 3)

theorem textualCase  :
    ((words.drop 13).take 12 = ["אין", "לי", "אלא", "אשה", "ואמה", "בת", "אשה", "ובת", "בתה", "ובת", "בנה", "מנין"]) ∧
    (burned 2 = true ∧ burned 3 = true ∧ burned 4 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 45).take 4 = ["מנין", "לעשות", "זכרים", "כנקבות"]) ∧
    (burned 3 = burned 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LewdnessAndTheMalesLikeFemales
