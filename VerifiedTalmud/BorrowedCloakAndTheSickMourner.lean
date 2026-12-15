import VerifiedTalmud.Catalog
/-! 26b:19–20. The first flag says he told the lender what he borrowed it for, the second that the cloak is borrowed. Having told him, he rends, mends and pays for the tear; otherwise he may not touch it. רשב"ג in this baraita is taken as Rabban Shimon ben Gamliel of Usha (rabban-shimon-b-gamliel-(ii)); this identification is assumed. The first flag says he is sick, the second that a relative died. A sick person is not told, lest he lose his composure. -/
namespace Talmud.BorrowedCloakAndTheSickMourner
open Catalog

def paragraph19 : List String := ["רשב\"ג", "אומר", "האומר", "לחבירו", "השאילני", "חלוקך", "ואלך", "ואבקר", "את", "אבא", "שהוא", "חולה", "והלך", "ומצאו", "שמת", "קורע", "ומאחו", "וכשיבא", "לביתו", "מחזיר", "לו", "חלוקו", "ונותן", "לו", "דמי", "קרעו", "ואם", "לא", "הודיעו", "הרי", "זה", "לא", "יגע", "בו"]
def paragraph20 : List String := ["ת\"ר", "חולה", "שמת", "לו", "מת", "אין", "מודיעין", "אותו", "שמת", "שמא", "תטרף", "דעתו", "עליו", "ואין", "מקרעין", "בפניו", "ומשתקין", "את", "הנשים", "מפניו"]

def words : List String := paragraph19 ++ paragraph20
abbrev mayRend (informed borrowed : Bool) : Bool := informed || !borrowed
abbrev tellDeath (sick relativeDied : Bool) : Bool := relativeDied && !sick

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 0).take 1 = ["רשב\"ג"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 26).take 8 = ["ואם", "לא", "הודיעו", "הרי", "זה", "לא", "יגע", "בו"]) ∧
    (mayRend i true = i ∧ mayRend i false = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 35).take 8 = ["חולה", "שמת", "לו", "מת", "אין", "מודיעין", "אותו", "שמת"]) ∧
    (tellDeath true d = false ∧ tellDeath false d = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.BorrowedCloakAndTheSickMourner
