import VerifiedTalmud.Catalog
/-! 13a:16, 13a:19. Distinguish intending to read from intending to discharge a precept. Both tests exclude mere proofreading and include fully intentional recitation. Only a reader lacking the second intention separates them. Number only the junctions in textual order, beginning between the first two blessings. A change occurs just between the last passage and True and Firm. This is a test of the junction, before individual grounds for greeting. -/
namespace Talmud.ReadingToCheckTheCopy
open Catalog

def paragraph16 : List String := ["מתני׳", "היה", "קורא", "בתורה", "והגיע", "זמן", "המקרא", "אם", "כוון", "לבו", "יצא"]
def paragraph19 : List String := ["אלו", "הן", "בין", "הפרקים", "בין", "ברכה", "ראשונה", "לשניה", "בין", "שניה", "לשמע", "בין", "שמע", "לוהיה", "אם", "שמוע", "בין", "והיה", "אם", "שמוע", "לויאמר", "בין", "ויאמר", "לאמת", "ויציב"]
def context13ap20 : List String := ["ר'", "יהודה", "אומר", "בין", "ויאמר", "לאמת", "ויציב", "לא", "יפסיק"]
def context13ap22 : List String := ["גמ׳", "ש\"מ", "מצות", "צריכות", "כוונה"]
def context13ap23 : List String := ["מאי", "אם", "כוון", "לבו", "לקרות", "לקרות", "והא", "קא", "קרי"]
def context13ap24 : List String := ["בקורא", "להגיה:"]
def words : List String := paragraph16 ++ paragraph19

def counts (reading intent strict : Bool) := reading && (!strict || intent)
def interval (n : Nat) (yehuda : Bool) : Prop := 1 ≤ n ∧ n ≤ 5 ∧ (yehuda = true → n < 5)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((context13ap20.drop 1).take 1 = ["יהודה"]) else
  false

theorem countermodel (reads intent : Bool) :
    ((context13ap22.drop 1).take 4 = ["ש\"מ", "מצות", "צריכות", "כוונה"] ∧
     (context13ap23.drop 0).take 5 = ["מאי", "אם", "כוון", "לבו", "לקרות"] ∧
     (context13ap24.drop 0).take 2 = ["בקורא", "להגיה:"] ∧
     (words.drop 7).take 4 = ["אם", "כוון", "לבו", "יצא"]) ∧
    ((counts reads intent true ≠ counts reads intent false ↔ reads = true ∧ intent = false) ∧ counts false intent false = false ∧ counts true true true = true) := by
  refine ⟨by decide, ?_⟩
  cases reads <;> cases intent <;> decide

theorem lastBoundary (n : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 32).take 4 = ["בין", "ויאמר", "לאמת", "ויציב"]) ∧
    ((interval n false ∧ ¬interval n true) ↔ n = 5) := by
  refine ⟨by decide, ?_⟩
  simp [interval]
  omega

end Talmud.ReadingToCheckTheCopy
