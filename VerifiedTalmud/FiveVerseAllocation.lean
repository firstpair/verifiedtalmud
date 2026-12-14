import VerifiedTalmud.Catalog
/-! 22a:8–11. Assume no repetition, verse splitting or borrowing. Each reader needs at least three whole verses. After three verses out of five the ordinary minimum requires one more verse, while the stricter opening rule requires three. -/
namespace Talmud.FiveVerseAllocation
open Catalog

def paragraph8 : List String := ["ושמואל", "אמר", "פוסק", "מאי", "טעמא", "לא", "אמר", "דולג", "גזירה", "משום", "הנכנסין", "ומשום", "היוצאין"]
def paragraph9 : List String := ["מיתיבי", "פרשה", "של", "ששה", "פסוקים", "קורין", "אותה", "בשנים", "ושל", "חמשה", "פסוקים", "ביחיד", "קרא", "ראשון", "שלשה", "השני", "קורא", "שנים", "מפרשה", "זו", "ואחד", "מפרשה", "אחרת", "ויש", "אומרים", "שלשה", "לפי", "שאין", "מתחילין", "בפרשה", "פחות", "משלשה", "פסוקים"]
def paragraph10 : List String := ["ואם", "איתא", "למאן", "דאמר", "דולג", "נדלוג", "ולמאן", "דאמר", "פוסק", "נפסוק"]
def paragraph11 : List String := ["שאני", "התם", "דאפשר", "בהכי"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11
def twoReaders (n : Nat) : Prop := ∃ a b : Nat, 3 ≤ a ∧ 3 ≤ b ∧ a + b = n

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 0).take 1 = ["ושמואל"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 14).take 11 = ["פרשה", "של", "ששה", "פסוקים", "קורין", "אותה", "בשנים", "ושל", "חמשה", "פסוקים", "ביחיד"]) ∧
    (twoReaders n ↔ 6 ≤ n) := by
  refine ⟨by decide, ?_⟩
  constructor
  · rintro ⟨a,b,ha,hb,h⟩
    omega
  · intro h
    exact ⟨3,n-3,by omega,by omega,by omega⟩

theorem consequence (k : Nat) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 28).take 8 = ["השני", "קורא", "שנים", "מפרשה", "זו", "ואחד", "מפרשה", "אחרת"] ∧
     (words.drop 36).take 3 = ["ויש", "אומרים", "שלשה"]) ∧
    ((3 ≤ 2 + k ∧ k < 3) ↔ k = 1 ∨ k = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.FiveVerseAllocation
