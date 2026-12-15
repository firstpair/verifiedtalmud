import VerifiedTalmud.Catalog
/-! 42a:8–9. Deposit, loan, robbery, oppression and lost property are monetary, so only monetary claims bring it; a fine is excluded. The flag marks a monetary claim. Rabbi Shimon, the Tanna Rabbi Shimon bar Yoḥai; anyone the model marks as its source is he. -/
namespace Talmud.FalseOathOnlyForMoneyClaims
open Catalog

def paragraph8 : List String := ["איתיביה", "ר\"ש", "אומר", "יכול", "האומר", "לחבירו", "אנסת", "ופיתית", "את", "בתי", "והוא", "אומר", "לא", "אנסתי", "ולא", "פיתיתי", "המית", "שורך", "את", "עבדי", "והוא", "אומר", "לא", "המית", "או", "שאמר", "לו", "עבדו", "הפלת", "את", "שיני", "וסימית", "את", "עיני", "והוא", "אומר", "לא", "הפלתי", "ולא", "סימיתי", "ונשבע", "והודה", "יכול", "יהא", "חייב"]
def paragraph9 : List String := ["ת\"ל", "(ויקרא", "ה,", "כא)", "וכחש", "בעמיתו", "בפקדון", "או", "בתשומת", "יד", "או", "בגזל", "או", "עשק", "את", "עמיתו", "או", "מצא", "אבידה", "וכחש", "בה", "ונשבע", "על", "שקר", "מה", "אלו", "מיוחדין", "שהן", "ממון", "אף", "כל", "שהן", "ממון", "יצאו", "אלו", "שהן", "קנס"]

def words : List String := paragraph8 ++ paragraph9
abbrev offering (monetary : Bool) : Bool := monetary
abbrev excludes (p : Person) : Bool := decide (p = «shimon-bar-yochai»)

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 1).take 2 = ["ר\"ש", "אומר"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 69).take 9 = ["מה", "אלו", "מיוחדין", "שהן", "ממון", "אף", "כל", "שהן", "ממון"]) ∧
    (offering true = true ∧ offering false = false ∧ offering m = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 4 = ["איתיביה", "ר\"ש", "אומר", "יכול"]) ∧
    (∀ p : Person, excludes p = true → p = «shimon-bar-yochai») := by
  refine ⟨by decide, ?_⟩
  intro p h
  exact of_decide_eq_true h

end Talmud.FalseOathOnlyForMoneyClaims
