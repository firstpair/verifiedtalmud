import VerifiedTalmud.Catalog
/-! 9a:1–2. A blow that causes less than a peruta of damage is punished by flogging, since there is nothing to pay. blow is the damage and peruta the value of one peruta. A resident alien is exiled for killing another resident alien, but not for killing a Jew. The first flag is that the killer is a resident alien; the second that the victim is a resident alien. Plain Rav Kahana in this paragraph is left unnamed, as the catalog does not yet distinguish him. -/
namespace Talmud.BlowWorthLessThanAPeruta
open Catalog

def paragraph1 : List String := ["שאין", "בה", "שוה", "פרוטה", "דא\"ר", "אמי", "א\"ר", "יוחנן", "הכהו", "הכאה", "שאין", "בה", "שוה", "פרוטה", "לוקה", "ולא", "מקשינן", "הכאה", "לקללה:"]
def paragraph2 : List String := ["חוץ", "מעל", "ידי", "גר", "תושב", "וכו':", "אלמא", "גר", "תושב", "עובד", "כוכבים", "הוא", "אימא", "סיפא", "גר", "תושב", "גולה", "ע\"י", "גר", "תושב", "אמר", "רב", "כהנא", "לא", "קשיא", "כאן", "בגר", "תושב", "שהרג", "גר", "תושב", "כאן", "בגר", "תושב", "שהרג", "ישראל"]

def words : List String := paragraph1 ++ paragraph2
abbrev flogged (blow peruta : Nat) : Bool := decide (blow < peruta)
abbrev exiled (killerResident victimResident : Bool) : Bool := !killerResident || victimResident

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 4).take 2 = ["דא\"ר", "אמי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 7).take 1 = ["יוחנן"]) else
  false

theorem textualCase (p : Nat) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 8).take 7 = ["הכהו", "הכאה", "שאין", "בה", "שוה", "פרוטה", "לוקה"]) ∧
    (flogged 0 (p + 1) = true ∧ flogged (p + 1) (p + 1) = false) := by
  refine ⟨by decide, ?_⟩
  simp [flogged]

theorem consequence (v : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 33).take 6 = ["גר", "תושב", "גולה", "ע\"י", "גר", "תושב"]) ∧
    (exiled true true = true ∧ exiled true false = false ∧ exiled false v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.BlowWorthLessThanAPeruta
