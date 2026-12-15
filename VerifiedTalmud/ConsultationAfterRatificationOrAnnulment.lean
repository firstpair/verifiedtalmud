import VerifiedTalmud.Catalog
/-! 69a:3–4. True denotes ratification and false annulment. Record permission to request dissolution, without assuming it will be granted. Test whether a single policy independent of the act matches both answers. -/
namespace Talmud.ConsultationAfterRatificationOrAnnulment
open Catalog

def paragraph3 : List String := ["בעי", "רבא", "יש", "שאלה", "בהקם", "או", "אין", "שאלה", "בהקם", "את\"ל", "יש", "שאלה", "בהקם", "יש", "שאלה", "בהפר", "או", "אין", "שאלה", "בהפר"]
def paragraph4 : List String := ["ת\"ש", "דא\"ר", "יוחנן", "נשאלין", "על", "ההקם", "ואין", "נשאלין", "על", "ההפר"]

def words : List String := paragraph3 ++ paragraph4
abbrev requestAllowed (ratified : Bool) := ratified

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 22).take 1 = ["יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 9 = ["בעי", "רבא", "יש", "שאלה", "בהקם", "או", "אין", "שאלה", "בהקם"] ∧
     (words.drop 13).take 7 = ["יש", "שאלה", "בהפר", "או", "אין", "שאלה", "בהפר"] ∧
     (words.drop 23).take 7 = ["נשאלין", "על", "ההקם", "ואין", "נשאלין", "על", "ההפר"]) ∧
    (requestAllowed true = true ∧ requestAllowed false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 23).take 7 = ["נשאלין", "על", "ההקם", "ואין", "נשאלין", "על", "ההפר"]) ∧
    (¬ ∃ a : Bool, requestAllowed true = a ∧ requestAllowed false = a) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ConsultationAfterRatificationOrAnnulment
