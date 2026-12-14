import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 18b:6–7. The first flag marks that he acts as the court’s agent, the second that he was put under oath. Job, Ezra and Chronicles, and Daniel, which Zekharya ben Kevutal says he often read before him. -/
namespace Talmud.ReadingBeforeTheHighPriest
open Catalog

def paragraph6 : List String := ["מתני׳", "מסרוהו", "זקני", "בית", "דין", "לזקני", "כהונה", "והעלוהו", "בית", "אבטינס", "והשביעוהו", "ונפטרו", "והלכו", "להם", "ואמרו", "לו", "אישי", "כהן", "גדול", "אנו", "שלוחי", "בית", "דין", "ואתה", "שלוחנו", "ושליח", "בית", "דין", "משביעין", "אנו", "עליך", "במי", "ששכן", "שמו", "בבית", "הזה", "שלא", "תשנה", "דבר", "מכל", "מה", "שאמרנו", "לך", "הוא", "פורש", "ובוכה", "והן", "פורשין", "ובוכין"]
def paragraph7 : List String := ["אם", "(הוא)", "היה", "חכם", "דורש", "ואם", "לאו", "תלמידי", "חכמים", "דורשים", "לפניו", "ואם", "רגיל", "לקרות", "קורא", "ואם", "לאו", "קורין", "לפניו", "ובמה", "קורין", "לפניו", "באיוב", "ובעזרא", "ובדברי", "הימים", "זכריה", "בן", "קבוטל", "אומר", "פעמים", "הרבה", "קריתי", "לפניו", "בדניאל"]

def words : List String := paragraph6 ++ paragraph7
abbrev mustNotChange (courtAgent sworn : Bool) := courtAgent && sworn

def inPassage (p : Person) : Bool :=
  if p = «zekharya-b-kevutal» then decide ((words.drop 75).take 3 = ["זכריה", "בן", "קבוטל"]) else
  false

theorem textualCase (a s : Bool) :
    (inPassage «zekharya-b-kevutal» = true ∧
     (words.drop 19).take 6 = ["אנו", "שלוחי", "בית", "דין", "ואתה", "שלוחנו"]) ∧
    (mustNotChange a s = true ↔ (a = true ∧ s = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases s <;> decide

theorem consequence (b d : Nat) :
    (inPassage «zekharya-b-kevutal» = true ∧
     (words.drop 71).take 4 = ["באיוב", "ובעזרא", "ובדברי", "הימים"]) ∧
    (b = 3 → d = 1 → b + d = 4) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ReadingBeforeTheHighPriest
