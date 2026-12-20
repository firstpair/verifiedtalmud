import VerifiedTalmud.Catalog
/-! 90a:16. Restrict to the examples compared in Rabbi Eliezer’s teaching. The birth offering is the one for which the burnt offering is listed first. Distinguish the order in which the Torah names the offerings from the order of offering them. The sequences differ in the childbirth passage alone in this model. -/
namespace Talmud.FirstInTheVerse
open Catalog

def words : List String := ["תא", "שמע", "ר\"א", "אומר", "כל", "מקום", "שנתחלפה", "חטאת", "חטאת", "קודמת", "וכאן", "(ביולדת)", "עולה", "קודמת"]
def context90ap18 : List String := ["אמר", "רבא", "למקראה", "הקדימה", "הכתוב:"]
def context90ap14 : List String := ["אלא", "זה", "בנה", "אב", "לכל", "חטאות", "שיקדמו", "לעולה", "הבאות", "עמהן", "בין", "חטאת", "העוף", "לעולת", "העוף", "בין", "חטאת", "בהמה", "לעולת", "בהמה", "ואפי'", "חטאת", "העוף", "לעולת", "בהמה"]


def burntFirst (birth textual : Bool) := birth && textual

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 2).take 2 = ["ר\"א", "אומר"]) else
  if p = «rava» then decide ((context90ap18.drop 0).take 2 = ["אמר", "רבא"]) else
  false

theorem apparentException (birth : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (context90ap14.drop 6).take 4 = ["שיקדמו", "לעולה", "הבאות", "עמהן"] ∧
     (words.drop 4).take 6 = ["כל", "מקום", "שנתחלפה", "חטאת", "חטאת", "קודמת"] ∧
     (words.drop 10).take 4 = ["וכאן", "(ביולדת)", "עולה", "קודמת"]) ∧
    (burntFirst birth true ≠ false ↔ birth = true) := by
  refine ⟨by decide, ?_⟩
  cases birth <;> decide

theorem readingAndPractice (b : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (context90ap18.drop 2).take 3 = ["למקראה", "הקדימה", "הכתוב:"] ∧
     (words.drop 10).take 4 = ["וכאן", "(ביולדת)", "עולה", "קודמת"]) ∧
    (burntFirst b true ≠ burntFirst b false ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.FirstInTheVerse
