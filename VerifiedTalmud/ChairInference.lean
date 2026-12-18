import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 32a:17. Moses argues from three supports failing to one failing all the more.
MODEL: Use a monotone threshold in number of supports as a reconstruction of the analogy.
-/
namespace Talmud.ChairInference
open Catalog

def test (v : Person) (required supports : Nat) := v=«moses» ∧ required≤supports

def attribution17 : List String := ["(שמות", "לב,", "י)", "ואעשה", "אותך", "לגוי", "גדול", "וגו'", "אמר", "רבי", "אלעזר", "אמר", "משה", "לפני", "הקדוש", "ב\"ה", "רבונו", "של", "עולם", "ומה", "כסא", "של", "שלש", "רגלים", "אינו", "יכול", "לעמוד", "לפניך", "בשעת", "כעסך", "כסא", "של", "רגל", "אחד", "על", "אחת", "כמה", "וכמה"]

def participant (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((attribution17.drop 9).take 2 = ["רבי", "אלעזר"]) else
  false

theorem weaker (r n : Nat) (h : ¬test «moses» r 3) (k : n≤3) :
    (participant «rabbi-elazar-b-pedat» = true) ∧
    (¬test «moses» r n) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> omega

theorem converse (r : Nat) :
    (participant «rabbi-elazar-b-pedat» = true) ∧
    ((¬test «moses» r 1 ∧ test «moses» r 3) ↔ r=2 ∨ r=3) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> omega

end Talmud.ChairInference
