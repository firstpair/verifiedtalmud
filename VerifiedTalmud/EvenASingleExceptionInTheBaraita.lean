import VerifiedTalmud.Catalog
/-! 99a:19. Count exceptions among a total of n plus one verses, with n accepted. This models the baraita’s classification of the claim. Group the two forms of inference together and keep textual details separate. Count only the listed kinds. -/
namespace Talmud.EvenASingleExceptionInTheBaraita
open Catalog

def words : List String := ["תניא", "אידך", "כי", "דבר", "ה'", "בזה", "זה", "האומר", "אין", "תורה", "מן", "השמים", "ואפילו", "אמר", "כל", "התורה", "כולה", "מן", "השמים", "חוץ", "מפסוק", "זה", "שלא", "אמרו", "הקדוש", "ברוך", "הוא", "אלא", "משה", "מפי", "עצמו", "זהו", "כי", "דבר", "ה'", "בזה", "ואפילו", "אמר", "כל", "התורה", "כולה", "מן", "השמים", "חוץ", "מדקדוק", "זה", "מקל", "וחומר", "זה", "מגזרה", "שוה", "זו", "זה", "הוא", "כי", "דבר", "ה'", "בזה"]

abbrev exceptionCount (verses details inferences : Nat) := verses + details + inferences

def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 28).take 1 = ["משה"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «moses» = true ∧
     (words.drop 19).take 12 = ["חוץ", "מפסוק", "זה", "שלא", "אמרו", "הקדוש", "ברוך", "הוא", "אלא", "משה", "מפי", "עצמו"]) ∧
    (exceptionCount ((n+1)-n) 0 0 = 1) := by
  refine ⟨by decide, ?_⟩
  unfold exceptionCount; omega

theorem consequence (d i : Nat) :
    (inPassage «moses» = true ∧
     (words.drop 43).take 9 = ["חוץ", "מדקדוק", "זה", "מקל", "וחומר", "זה", "מגזרה", "שוה", "זו"]) ∧
    (0 < exceptionCount 0 d i ↔ 0 < d ∨ 0 < i) := by
  refine ⟨by decide, ?_⟩
  unfold exceptionCount; omega

end Talmud.EvenASingleExceptionInTheBaraita
