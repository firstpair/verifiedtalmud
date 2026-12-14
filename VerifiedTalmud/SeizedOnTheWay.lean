import VerifiedTalmud.Catalog
/-! 79a:1. The first flag marks that the donkey was seized, the second that it was seized on the way it was hired to go. He says: yours is before you, and owes nothing more. -/
namespace Talmud.SeizedOnTheWay
open Catalog

def words : List String := ["דברי", "ר\"ש", "בן", "אלעזר", "שהיה", "ר\"ש", "בן", "אלעזר", "אומר", "אם", "בדרך", "הילוכה", "ניטלה", "אומר", "לו", "הרי", "שלך", "לפניך", "ואם", "לא", "חייב", "להעמיד", "לו", "חמור"]

abbrev ownerMustProvide (seized onRoute : Bool) := seized && !onRoute

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-elazar» then decide ((words.drop 6).take 3 = ["בן", "אלעזר", "אומר"]) else
  false

theorem textualCase (s o : Bool) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 18).take 6 = ["ואם", "לא", "חייב", "להעמיד", "לו", "חמור"]) ∧
    (ownerMustProvide s o = true ↔ (s = true ∧ o = false)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases o <;> decide

theorem consequence  :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 9).take 9 = ["אם", "בדרך", "הילוכה", "ניטלה", "אומר", "לו", "הרי", "שלך", "לפניך"]) ∧
    (ownerMustProvide true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SeizedOnTheWay
