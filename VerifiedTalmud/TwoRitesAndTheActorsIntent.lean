import VerifiedTalmud.Catalog
/-! 39b:1. Relevant means one of the two rites in the comparison with four on 39a. The flags denote disqualifying intent. The argument extends the performer rule to ordinary animals. Within the pair, changing the owner’s intent alone has no effect. -/
namespace Talmud.TwoRitesAndTheActorsIntent
open Catalog

def words : List String := ["מקום", "שאין", "מחשבה", "פוסלת", "בחולין", "אלא", "בשתי", "עבודות", "אינו", "דין", "שלא", "יהא", "הכל", "הולך", "אלא", "אחר", "השוחט"]

abbrev invalid575 (relevant actor _owner : Bool) := relevant && actor

theorem textualCase (a o : Bool) :
    ((words.drop 0).take 8 = ["מקום", "שאין", "מחשבה", "פוסלת", "בחולין", "אלא", "בשתי", "עבודות"]) ∧
    (invalid575 false a o = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases o <;> decide

theorem consequence (a o : Bool) :
    ((words.drop 8).take 9 = ["אינו", "דין", "שלא", "יהא", "הכל", "הולך", "אלא", "אחר", "השוחט"]) ∧
    (invalid575 true a o = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases o <;> decide

end Talmud.TwoRitesAndTheActorsIntent
