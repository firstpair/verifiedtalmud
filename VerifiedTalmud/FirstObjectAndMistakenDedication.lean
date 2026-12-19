import VerifiedTalmud.Catalog
/-! 31a:1–4. In the first explanation each of the three first objects differs from the description. Beit Shammai transfer the effect of mistaken substitution to initial consecration. Beit Hillel restrict that effect to substitution. This models the explanation under examination. Use elapsed hours from midnight. Even substitution waits for the appointed time. This supplies the objection to overriding the description merely because the first object has appeared. -/
namespace Talmud.FirstObjectAndMistakenDedication
open Catalog

def paragraph1 : List String := ["וב\"ה", "אומרים", "אין", "הקדש", "כיצד", "אמר", "שור", "שחור", "שיצא", "מביתי", "ראשון", "הרי", "הוא", "הקדש", "ויצא", "לבן", "בית", "שמאי", "אומרים", "הקדש", "ובית", "הלל", "אומרים", "אינו", "הקדש", "דינר", "זהב", "שיעלה", "בידי", "ראשון", "הרי", "הוא", "הקדש", "ועלה", "של", "כסף", "בית", "שמאי", "אומרים", "הקדש", "ובית", "הלל", "אומרים", "אינו", "הקדש", "חבית", "של", "יין", "שתעלה", "בידי", "ראשונה", "הרי", "היא", "הקדש", "ועלתה", "של", "שמן", "בש\"א", "הקדש", "ובה\"א", "אינו", "הקדש:"]
def paragraph2 : List String := ["גמ׳", "בית", "שמאי", "אומרים", "הקדש", "כו':", "מאי", "טעמייהו", "דבית", "שמאי", "דילפינן", "תחלת", "הקדש", "מסוף", "הקדש", "מה", "תמורה", "אפי'", "בטעות", "אף", "הקדש", "אפי'", "בטעות"]
def paragraph3 : List String := ["ובה\"א", "הני", "מילי", "תמורה", "אבל", "אחותי", "הקדש", "בטעות", "לא", "מחתינן"]
def paragraph4 : List String := ["ולב\"ש", "מה", "אילו", "אמר", "ה\"ז", "תחת", "זה", "לחצי", "היום", "מי", "הויא", "תמורה", "מההיא", "שעתא", "אלא", "עד", "דמטי", "חצי", "היום", "הוא", "דהויא", "תמורה", "ה\"נ", "לכי", "מיגליא", "מילתא"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
inductive Example where
  | ox | coin | cask
  deriving DecidableEq
def initialView (_item : Example) (transfer error : Bool) := !error || transfer
def effective (now appointed : Nat) := appointed ≤ now

theorem textualCase (i : Example) (err : Bool) :
    ((words.drop 6).take 5 = ["שור", "שחור", "שיצא", "מביתי", "ראשון"] ∧
     (words.drop 25).take 2 = ["דינר", "זהב"] ∧
     (words.drop 45).take 3 = ["חבית", "של", "יין"] ∧
     (words.drop 72).take 5 = ["דילפינן", "תחלת", "הקדש", "מסוף", "הקדש"] ∧
     (words.drop 89).take 6 = ["אבל", "אחותי", "הקדש", "בטעות", "לא", "מחתינן"]) ∧
    (initialView i true err ≠ initialView i false err ↔ err = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases err <;> decide

theorem consequence (t : Nat) :
    ((words.drop 102).take 5 = ["לחצי", "היום", "מי", "הויא", "תמורה"] ∧
     (words.drop 110).take 4 = ["עד", "דמטי", "חצי", "היום"]) ∧
    (t < 12 → ¬ effective t 12 ∧ effective (t+12) 12) := by
  refine ⟨by decide, ?_⟩
  unfold effective
  omega

end Talmud.FirstObjectAndMistakenDedication
