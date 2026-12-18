import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
import VerifiedTalmud.Completion
/-! Menachot 30a:5–9 and Bava Batra 15a:3–8. MODEL:
a cut at k means the second reader starts at k+1. Apply the earlier
result on the two accounts of the last eight verses. An assignment
may return to the original reader outside that block. -/
namespace Talmud.ClosingReaders
open Catalog

open Completion

def divide (p q : Person) (k i : Nat) := if i≤k then p else q

def attribution5 : List String := ["אמר", "רבי", "יהושע", "בר", "אבא", "אמר", "רב", "גידל", "אמר", "רב", "שמנה", "פסוקים", "שבתורה", "יחיד", "קורא", "אותן", "בבהכ\"נ", "כמאן", "דלא", "כר\"ש"]
def attribution6 : List String := ["דתניא", "(דברים", "לד,", "ה)", "וימת", "שם", "משה", "עבד", "יי'", "אפשר", "משה", "חי", "וכתב", "וימת", "שם", "משה", "אלא", "עד", "כאן", "כתב", "משה", "מכאן", "ואילך", "כתב", "יהושע", "בן", "נון", "דברי", "רבי", "יהודה", "ואמרי", "לה", "רבי", "נחמיה"]
def attribution8 : List String := ["אלא", "עד", "כאן", "הקב\"ה", "אומר", "ומשה", "כותב", "ואומר", "מכאן", "ואילך", "הקב\"ה", "אומר", "ומשה", "כותב", "בדמע", "כמה", "שנאמר", "להלן", "(ירמיהו", "לו,", "יח)", "ויאמר", "להם", "ברוך", "מפיו", "יקרא", "אלי", "את", "כל", "הדברים", "האלה", "ואני", "כותב", "על", "הספר", "בדיו"]
def attribution9 : List String := ["לימא", "דלא", "כר\"ש", "אפי'", "תימא", "ר\"ש", "הואיל", "ואישתני", "אישתני"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-abba» then decide ((attribution5.drop 1).take 4 = ["רבי", "יהושע", "בר", "אבא"]) else
  if p = «rav-giddel» then decide ((attribution5.drop 6).take 2 = ["רב", "גידל"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((attribution6.drop 28).take 2 = ["רבי", "יהודה"]) else
  if p = «rabbi-nehemiyah» then decide ((attribution6.drop 32).take 2 = ["רבי", "נחמיה"]) else
  if p = «joshua» then decide ((attribution6.drop 24).take 3 = ["יהושע", "בן", "נון"]) else
  if p = «nun1» then decide ((attribution6.drop 25).take 2 = ["בן", "נון"]) else
  if p = «moses» then decide ((attribution6.drop 19).take 3 = ["כתב", "משה", "מכאן"]) else
  if p = «barukh-ben-neriah» then decide ((attribution8.drop 21).take 3 = ["ויאמר", "להם", "ברוך"]) else
  if p = «shimon-bar-yochai» then decide ((attribution9.drop 4).take 2 = ["תימא", "ר\"ש"]) else
  false

theorem cut (e : Ending) (p q : Person) (k : Nat) :
    (participant «rabbi-yehoshua-b-abba» = true ∧
     participant «rav-giddel» = true ∧
     participant «rabbi-yehudah-b-ilai» = true ∧
     participant «rabbi-nehemiyah» = true ∧
     participant «joshua» = true ∧
     participant «nun1» = true ∧
     participant «moses» = true ∧
     participant «barukh-ben-neriah» = true ∧
     participant «shimon-bar-yochai» = true) ∧
    (reading «rav» e (divide p q k) ↔ p=q ∨ k<5 ∨ 12≤k) := by
  refine ⟨by decide, ?_⟩
  rw [one_reader]
  constructor
  · intro h
    by_cases a : k<5
    · exact Or.inr (Or.inl a)
    by_cases b : 12≤k
    · exact Or.inr (Or.inr b)
    have w := h 12 (by decide) (by decide)
    simp [divide,b,Nat.le_of_not_gt a] at w
    exact Or.inl w.symm
  · intro h i lo hi
    unfold divide
    split <;> split <;> grind

theorem alternative (p q : Person) (k : Nat) :
    (participant «rabbi-yehudah-b-ilai» = true ∧
     participant «rabbi-nehemiyah» = true ∧
     participant «joshua» = true ∧
     participant «nun1» = true ∧
     participant «moses» = true ∧
     participant «barukh-ben-neriah» = true ∧
     participant «shimon-bar-yochai» = true) ∧
    (reading «rav» .successor (divide p q k) ↔ reading «rav» .tears (divide p q k)) := by
  refine ⟨by decide, ?_⟩
  rw [(cut .successor p q k).2,(cut .tears p q k).2]

theorem lastEight (e : Ending) (p q : Person) (different : p≠q) (k : Nat) :
    (participant «rabbi-yehoshua-b-abba» = true ∧
     participant «rav-giddel» = true) ∧
    (¬ reading «rav» e (divide p q k) ↔ k ∈ [5,6,7,8,9,10,11]) := by
  refine ⟨by decide, ?_⟩
  rw [(cut e p q k).2]; simp [different]; omega

theorem writers (e : Ending) (h : reports «rabbi-yehudah-b-ilai» e ∨ reports «rabbi-nehemiyah» e) (k : Nat) :
    (participant «rabbi-yehudah-b-ilai» = true ∧
     participant «rabbi-nehemiyah» = true ∧
     participant «joshua» = true ∧
     participant «nun1» = true ∧
     participant «moses» = true) ∧
    (hand e 5 = «joshua» ∧ (reading «rav» e (divide «moses» «joshua» k) ↔ k<5 ∨ 12≤k)) := by
  refine ⟨by decide, ?_⟩
  constructor
  · rcases h with a|b
    · exact two_reports «rabbi-yehudah-b-ilai» (Or.inl rfl) e a 5 (by decide)
    · exact two_reports «rabbi-nehemiyah» (Or.inr rfl) e b 5 (by decide)
  · rw [(cut e «moses» «joshua» k).2]; simp +decide

theorem shimon (e : Ending) (h : reports «shimon-bar-yochai» e) (i : Nat)
    (lo : 5≤i) (hi : i≤12) (r : Nat → Person) (u : reading «rav» e r) :
    (participant «barukh-ben-neriah» = true ∧
     participant «shimon-bar-yochai» = true) ∧
    (hand e i = «moses» ∧ writtenInTears e i ∧ r i = r 5) := by
  refine ⟨by decide, ?_⟩
  have v := Completion.shimon e h i lo
  exact ⟨v.1,v.2,(one_reader e r).mp u i lo hi⟩

theorem notWriterRule (e : Ending) (p : Person) :
    (participant «shimon-bar-yochai» = true) ∧
    (reading «rav» e (fun _ => p)) := by
  refine ⟨by decide, ?_⟩
  exact (one_reader ..).mpr (by simp)

end Talmud.ClosingReaders
