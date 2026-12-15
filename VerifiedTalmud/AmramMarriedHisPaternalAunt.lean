import VerifiedTalmud.Catalog
/-! 58b:2–4. The flags mark his father’s wife and his father’s sister. Rabbi Akiva prefers his father’s wife, who is called his father’s nakedness; the father’s sister is not. The flags mark an aunt and kinship through the mother. Jochebed was Amram’s aunt on his father’s side, which a Noahide may marry; a maternal aunt is forbidden. -/
namespace Talmud.AmramMarriedHisPaternalAunt
open Catalog

def paragraph2 : List String := ["ורבי", "עקיבא", "מוטב", "לאוקמיה", "באשת", "אביו", "דאיקרי", "ערות", "אביו", "לאפוקי", "אחות", "אביו", "דשאר", "אביו", "איקרי", "ערות", "אביו", "לא", "איקרי"]
def paragraph3 : List String := ["ת\"ש", "(שמות", "ו,", "כ)", "ויקח", "עמרם", "את", "יוכבד", "דודתו", "מאי", "לאו", "דודתו", "מן", "האם"]
def paragraph4 : List String := ["לא", "דודתו", "מן", "האב"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev fathersNakedness (fathersWife fathersSister : Bool) : Bool := fathersWife
abbrev permittedToNoahide (aunt maternal : Bool) : Bool := !(aunt && maternal)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 0).take 2 = ["ורבי", "עקיבא"]) else
  if p = «amram» then decide ((words.drop 24).take 1 = ["עמרם"]) else
  if p = «yokheved» then decide ((words.drop 26).take 1 = ["יוכבד"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «amram» = true ∧
     inPassage «yokheved» = true ∧
     (words.drop 2).take 4 = ["מוטב", "לאוקמיה", "באשת", "אביו"]) ∧
    (fathersNakedness true s = true ∧ fathersNakedness false true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (x : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «amram» = true ∧
     inPassage «yokheved» = true ∧
     (words.drop 23).take 5 = ["ויקח", "עמרם", "את", "יוכבד", "דודתו"] ∧
     (words.drop 33).take 4 = ["לא", "דודתו", "מן", "האב"]) ∧
    (permittedToNoahide true false = true ∧ permittedToNoahide true true = false) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.AmramMarriedHisPaternalAunt
