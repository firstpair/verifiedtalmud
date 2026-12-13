import VerifiedTalmud.Catalog
/-! 49b:14. The four words glossing the particle occupy consecutive positions at the end of the passage. The gloss on one’s own initiative appears after the judicial oath and before every member of the fourfold list. -/
namespace Talmud.AmmiOathAndFourSenses
open Catalog

def words : List String := ["גופא", "אמר", "ר'", "אמי", "כל", "שבועה", "שהדיינין", "משביעין", "אותה", "אין", "בה", "משום", "שבועת", "ביטוי", "שנאמר", "(ויקרא", "ה,", "ד)", "או", "נפש", "כי", "תשבע", "לבטא", "בשפתים", "מעצמו", "כדר\"ל", "דאמר", "ר\"ל", "כי", "משתמש", "בארבע", "לשונות", "אי", "דלמא", "אלא", "דהא"]

def senses : List Nat := [32, 33, 34, 35]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 3).take 1 = ["אמי"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 27).take 1 = ["ר\"ל"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 28).take 4 = ["כי", "משתמש", "בארבע", "לשונות"] ∧
     (words.drop 32).take 4 = ["אי", "דלמא", "אלא", "דהא"]) ∧
    (senses = List.range' (words.length - 4) 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 4).take 5 = ["כל", "שבועה", "שהדיינין", "משביעין", "אותה"] ∧
     (words.drop 24).take 1 = ["מעצמו"] ∧
     (words.drop 25).take 1 = ["כדר\"ל"]) ∧
    (6 < (24 : Nat) ∧ senses.all (· > 24) = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AmmiOathAndFourSenses
