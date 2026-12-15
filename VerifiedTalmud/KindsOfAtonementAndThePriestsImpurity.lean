import VerifiedTalmud.Catalog
/-! 22b:12–13. The first flag marks impurity from a creeping animal, the second from a corpse. An owner impure from a creeping animal may still send his offering, while a priest so impure cannot serve, so the power of those who achieve atonement is the greater one. ר"ל is Reish Lakish. The flags are as before. A priest impure even from a creeping animal cannot effect acceptance, so by the a fortiori argument one impure from a corpse cannot either; a pure priest can. -/
namespace Talmud.KindsOfAtonementAndThePriestsImpurity
open Catalog

def paragraph12 : List String := ["אמר", "עולא", "תקע", "להו", "ר\"ל", "לדרומאי", "וכי", "איזה", "כח", "מרובה", "כח", "מכפרין", "או", "כח", "מתכפרין", "הוי", "אומר", "כח", "מתכפרין"]
def paragraph13 : List String := ["ומה", "במקום", "שנטמאו", "בעלים", "בשרץ", "משלחין", "קרבנותיהן", "כהן", "שנטמא", "בשרץ", "אינו", "מרצה", "מקום", "שנטמאו", "בעלים", "במת", "שאין", "משלחין", "קרבנותיהן", "כהן", "שנטמא", "במת", "אינו", "דין", "שאינו", "מרצה"]

def words : List String := paragraph12 ++ paragraph13
abbrev ownerSends (byCorpse : Bool) : Bool := !byCorpse
abbrev priestEffects (byCreeping byCorpse : Bool) : Bool := !byCreeping && !byCorpse

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 0).take 2 = ["אמר", "עולא"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 4).take 1 = ["ר\"ל"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 15).take 4 = ["הוי", "אומר", "כח", "מתכפרין"]) ∧
    (ownerSends c = !c ∧ priestEffects true false = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 38).take 7 = ["כהן", "שנטמא", "במת", "אינו", "דין", "שאינו", "מרצה"]) ∧
    (priestEffects c true = false ∧ priestEffects false false = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.KindsOfAtonementAndThePriestsImpurity
