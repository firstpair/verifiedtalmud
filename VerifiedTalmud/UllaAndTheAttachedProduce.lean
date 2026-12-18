import VerifiedTalmud.Catalog
/-! 139a:1–2. In Ulla’s two cases the son takes the attached produce through his father’s favorable disposition. An outside purchaser must account to the heirs for its appraised value. Allow a zero appraisal and assume no other adjustments. A positive appraisal removes the ambiguity. -/
namespace Talmud.UllaAndTheAttachedProduce
open Catalog

def paragraph1 : List String := ["והא", "תניא", "שמין", "את", "המחוברין", "ללוקח"]
def paragraph2 : List String := ["אמר", "עולא", "לא", "קשיא", "כאן", "בבנו", "כאן", "באחר", "הואיל", "ודעתו", "של", "אדם", "קרובה", "אצל", "בנו:"]

def words : List String := paragraph1 ++ paragraph2
abbrev owes1874 (son : Bool) (value : Nat) := if son then 0 else value

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 6).take 2 = ["אמר", "עולא"]) else
  false

theorem textualCase (v : Nat) :
    (inPassage «ulla» = true ∧
     (words.drop 2).take 4 = ["שמין", "את", "המחוברין", "ללוקח"] ∧
     (words.drop 10).take 4 = ["כאן", "בבנו", "כאן", "באחר"]) ∧
    (owes1874 true v ≠ owes1874 false v ↔ 0 < v) := by
  refine ⟨by decide, ?_⟩
  simp [owes1874] <;> omega

theorem consequence (s : Bool) (v : Nat) :
    (inPassage «ulla» = true ∧
     (words.drop 14).take 7 = ["הואיל", "ודעתו", "של", "אדם", "קרובה", "אצל", "בנו:"]) ∧
    (owes1874 s v = 0 ↔ s = true ∨ v = 0) := by
  refine ⟨by decide, ?_⟩
  cases s <;> simp [owes1874]

end Talmud.UllaAndTheAttachedProduce
