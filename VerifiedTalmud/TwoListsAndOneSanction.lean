import VerifiedTalmud.Catalog
/-! 31b:12. For cases otherwise subject to lashes use the no-double-sanction premise with payment taking priority in this reading. Inclusion in the two lists cannot entail simultaneous imposition. Test the sister example by varying eligibility for the age-based fine. That change affects lashes only if there is no other monetary liability, anticipating the next objection. -/
namespace Talmud.TwoListsAndOneSanction
open Catalog

def words : List String := ["הבא", "על", "אחותו", "ועל", "אחות", "אביו", "כו':", "ורמינהו", "אלו", "הן", "הלוקין", "הבא", "על", "אחותו", "ועל", "אחות", "אביו", "ועל", "אחות", "אמו", "ועל", "אחות", "אשתו", "ועל", "אשת", "אחיו", "ועל", "אשת", "אחי", "אביו", "ועל", "הנדה"]
def context32ap1 : List String := ["וקיימא", "לן", "דאינו", "לוקה", "ומשלם", "אמר", "עולא", "לא", "קשיא", "כאן", "באחותו", "נערה", "כאן", "באחותו", "בוגרת"]
def context29ap2 : List String := ["הבא", "על", "אחותו", "ועל", "אחות", "אביו", "ועל", "אחות", "אמו", "ועל", "אחות", "אשתו", "ועל", "אשת", "אחיו", "ועל", "אשת", "אחי", "אביו", "ועל", "הנדה", "יש", "להם", "קנס", "אע\"פ", "שהן", "בהכרת", "אין", "בהן", "מיתת", "בית", "דין:"]


def paid (fine other : Bool) := fine || other
def lashes (fine other : Bool) := !(paid fine other)

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((context32ap1.drop 5).take 2 = ["אמר", "עולא"]) else
  false

theorem apparentConflict (f o : Bool) :
    ((context29ap2.drop 21).take 3 = ["יש", "להם", "קנס"] ∧
     (context32ap1.drop 0).take 5 = ["וקיימא", "לן", "דאינו", "לוקה", "ומשלם"] ∧
     (words.drop 7).take 10 = ["ורמינהו", "אלו", "הן", "הלוקין", "הבא", "על", "אחותו", "ועל", "אחות", "אביו"]) ∧
    ((paid f o = true ∨ lashes f o = true) ∧ ¬ (paid f o = true ∧ lashes f o = true)) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases o <;> decide

theorem initialAnswer (o : Bool) :
    (inPassage «ulla» = true ∧
     (context32ap1.drop 9).take 6 = ["כאן", "באחותו", "נערה", "כאן", "באחותו", "בוגרת"] ∧
     (words.drop 17).take 15 = ["ועל", "אחות", "אמו", "ועל", "אחות", "אשתו", "ועל", "אשת", "אחיו", "ועל", "אשת", "אחי", "אביו", "ועל", "הנדה"]) ∧
    (lashes true o ≠ lashes false o ↔ o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.TwoListsAndOneSanction
