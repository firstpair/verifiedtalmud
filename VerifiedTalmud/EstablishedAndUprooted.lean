import VerifiedTalmud.Catalog
/-! 65a:1. In the mishnah aligned with Rabban Shimon ben Gamliel’s count, model qualifying occurrences and qualifying departures in their respective phases. Both cutoffs are three. Count qualifying testimonies for forewarning. The numerical test matches establishment of a pattern, without transferring the subject matter or rules of evidence. -/
namespace Talmud.EstablishedAndUprooted
open Catalog

def words : List String := ["קובעת", "לה", "וסת", "עד", "שתקבענה", "שלש", "פעמים", "ואין", "מטהרת", "מן", "הוסת", "עד", "שתעקר", "ממנה", "שלש", "פעמים", "ושור", "המועד", "דתנן", "אין", "השור", "נעשה", "מועד", "עד", "שיעידו", "בו", "שלשה", "פעמים:"]

def context64bp22 : List String := ["א\"ל", "לא", "סתמי", "היא", "ופשיט", "לך", "נישואין", "ומלקיות", "כרבי", "וסתות", "ושור", "המועד", "כרבן", "שמעון", "בן", "גמליאל"]
def context64bp23 : List String := ["נישואין", "הא", "דאמרן", "מלקיות", "דתנן", "מי", "שלקה", "ושנה", "ב\"ד", "כונסין", "אותו", "לכיפה", "ומאכילין", "אותו", "שעורים", "עד", "שתהא", "כריסו", "נבקעת", "וסתות", "דתנן", "אין", "האשה"]
def changes (establish undo : Nat) := (decide (3 ≤ establish),decide (3 ≤ undo))
def forewarned (testimonies : Nat) := decide (3 ≤ testimonies)
def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((context64bp22.drop 12).take 4 = ["כרבן", "שמעון", "בן", "גמליאל"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 5).take 11 = ["שלש", "פעמים", "ואין", "מטהרת", "מן", "הוסת", "עד", "שתעקר", "ממנה", "שלש", "פעמים"]) ∧
    (((context64bp23.drop 19).take 4 = ["וסתות", "דתנן", "אין", "האשה"]) ∧ ((changes n 0).1 = (changes 0 n).2 ∧ (changes 2 3) = (false,true))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  simp [changes]

theorem consequence (n : Nat) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 19).take 9 = ["אין", "השור", "נעשה", "מועד", "עד", "שיעידו", "בו", "שלשה", "פעמים:"]) ∧
    (((context64bp23.drop 19).take 4 = ["וסתות", "דתנן", "אין", "האשה"]) ∧ (forewarned n = (changes n 0).1 ∧ forewarned 2 = false ∧ forewarned 3 = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  simp [forewarned,changes]

end Talmud.EstablishedAndUprooted
