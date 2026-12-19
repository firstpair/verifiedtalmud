import VerifiedTalmud.Catalog
/-! 51a:18–21. The adjectives could be read morally. Instead use the objection that the likeness criterion must admit sound animals. Likeness is restricted here to the defect in question. Assume companionship alone needs only the relevant soundness. The additional requirement excludes precisely otherwise suitable animals unable to reproduce. -/
namespace Talmud.NoahCompanionshipAndSeed
open Catalog

def paragraph18 : List String := ["אמר", "קרא", "אתך", "אתך", "בדומין", "לך", "ודלמא", "נח", "גופיה", "טריפה", "הוה", "תמים", "כתיב", "ביה"]
def paragraph19 : List String := ["דלמא", "תמים", "בדרכיו", "צדיק", "כתיב", "ביה"]
def paragraph20 : List String := ["דלמא", "תמים", "בדרכיו", "וצדיק", "במעשיו", "לא", "מצית", "אמרת", "דנח", "גופיה", "טריפה", "הוה", "דאי", "ס\"ד", "נח", "טריפה", "הוה", "א\"ל", "רחמנא", "דכוותך", "עייל", "שלמין", "לא", "תעייל"]
def paragraph21 : List String := ["השתא", "דנפקא", "מאתך", "להחיות", "זרע", "למה", "לי", "אי", "מאתך", "ה\"א", "לצוותא", "בעלמא", "ואפי'", "זקן", "ואפי'", "סריס", "קמ\"ל", "להחיות", "זרע:"]

def words : List String := paragraph18 ++ paragraph19 ++ paragraph20 ++ paragraph21
def similar (noahSound sound : Bool) := noahSound == sound
def forSeed (sound fertile : Bool) := similar true sound && fertile

def inPassage (p : Person) : Bool :=
  if p = «noah» then decide ((words.drop 7).take 2 = ["נח", "גופיה"]) else
  false

theorem textualCase (noahSound : Bool) :
    (inPassage «noah» = true ∧
     (words.drop 3).take 3 = ["אתך", "בדומין", "לך"] ∧
     (words.drop 11).take 3 = ["תמים", "כתיב", "ביה"] ∧
     (words.drop 20).take 5 = ["דלמא", "תמים", "בדרכיו", "וצדיק", "במעשיו"] ∧
     (words.drop 41).take 3 = ["שלמין", "לא", "תעייל"]) ∧
    (similar noahSound true = true ↔ noahSound = true) := by
  refine ⟨by decide, ?_⟩
  cases noahSound <;> decide

theorem consequence (s f : Bool) :
    (inPassage «noah» = true ∧
     (words.drop 51).take 9 = ["אי", "מאתך", "ה\"א", "לצוותא", "בעלמא", "ואפי'", "זקן", "ואפי'", "סריס"] ∧
     (words.drop 60).take 3 = ["קמ\"ל", "להחיות", "זרע:"]) ∧
    ((similar true s = true ∧ forSeed s f = false) ↔ s = true ∧ f = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases f <;> decide

end Talmud.NoahCompanionshipAndSeed
