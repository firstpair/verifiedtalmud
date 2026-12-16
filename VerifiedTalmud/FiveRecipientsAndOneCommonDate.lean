import VerifiedTalmud.Catalog
/-! 87a:10–11. The introduction announces evidence for both Yohanan and Resh Lakish. The first report repeats Yohanan’s heading and validates the five clauses with a shared date and signatures below. Count distinct recipients already given the document. Even when all clauses are valid, no delivery remains outstanding only when all five have received it. -/
namespace Talmud.FiveRecipientsAndOneCommonDate
open Catalog

def paragraph10 : List String := ["תניא", "כוותיה", "דר'", "יוחנן", "תניא", "כוותיה", "דריש", "לקיש"]
def paragraph11 : List String := ["תניא", "כוותיה", "דר'", "יוחנן", "חמשה", "שכתבו", "בתוך", "הגט", "איש", "פלוני", "מגרש", "פלונית", "ופלוני", "פלונית", "ופלוני", "פלונית", "וזמן", "אחד", "לכולן", "והעדים", "מלמטה", "כולן", "כשרים", "ותנתן", "לכל", "אחת", "ואחת"]

def words : List String := paragraph10 ++ paragraph11
abbrev pending120 (received : Nat) := 5 - received

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 2).take 2 = ["דר'", "יוחנן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 6).take 2 = ["דריש", "לקיש"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 0).take 8 = ["תניא", "כוותיה", "דר'", "יוחנן", "תניא", "כוותיה", "דריש", "לקיש"] ∧
     (words.drop 12).take 4 = ["חמשה", "שכתבו", "בתוך", "הגט"] ∧
     (words.drop 24).take 7 = ["וזמן", "אחד", "לכולן", "והעדים", "מלמטה", "כולן", "כשרים"]) ∧
    (paragraph10.take 4 = paragraph11.take 4 ∧ paragraph11[4]? = some "חמשה") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 31).take 4 = ["ותנתן", "לכל", "אחת", "ואחת"]) ∧
    (n ≤ 5 → (pending120 n = 0 ↔ n = 5)) := by
  refine ⟨by decide, ?_⟩
  unfold pending120
  omega

end Talmud.FiveRecipientsAndOneCommonDate
