import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 72b:6. Take the princes in the order Jaazaniah, Pelatiah. Both names have the same middle word. Check the distinct fathers in their given order and test the swapped assignment. Count the two named princes once each. Restrict the count to the first verse. The comparison that follows says “about twenty-five”. -/
namespace Talmud.TwoPrincesAtTheEasternGate
open Catalog

def words : List String := ["מאן", "דאמר", "לרעה", "דכתיב", "(יחזקאל", "יא,", "א)", "ותבא", "אותי", "אל", "שער", "בית", "ה'", "הקדמוני", "הפונה", "קדימה", "והנה", "בפתח", "השער", "עשרים", "וחמשה", "איש", "ואראה", "בתוכם", "את", "יאזניה", "בן", "עזר", "ואת", "פלטיהו", "בן", "בניהו", "שרי", "העם", "וכתיב", "(יחזקאל", "ח,", "טז)", "ויבא", "אותי", "אל", "חצר", "בית", "ה'", "הפנימית", "והנה", "פתח", "היכל", "ה'", "בין", "האולם", "ובין", "המזבח", "כעשרים", "וחמשה", "איש", "אחוריהם", "אל", "היכל", "ה'", "ופניהם", "קדמה"]


def jaazaniah := (words.drop 25).take 3
def pelatiah := (words.drop 29).take 3
def pick (swap : Bool) : Person × Person :=
  if swap then («benaiah-father-of-pelatiah»,«azzur-father-of-jaazaniah») else («azzur-father-of-jaazaniah»,«benaiah-father-of-pelatiah»)

def inPassage (p : Person) : Bool :=
  if p = «jaazaniah-son-of-azzur» then decide ((words.drop 25).take 1 = ["יאזניה"]) else
  if p = «azzur-father-of-jaazaniah» then decide ((words.drop 26).take 2 = ["בן", "עזר"]) else
  if p = «pelatiah-son-of-benaiah» then decide ((words.drop 29).take 1 = ["פלטיהו"]) else
  if p = «benaiah-father-of-pelatiah» then decide ((words.drop 30).take 2 = ["בן", "בניהו"]) else
  false

theorem twoPatronymics (swap : Bool) :
    (inPassage «jaazaniah-son-of-azzur» = true ∧
     inPassage «azzur-father-of-jaazaniah» = true ∧
     inPassage «pelatiah-son-of-benaiah» = true ∧
     inPassage «benaiah-father-of-pelatiah» = true ∧
     (words.drop 25).take 9 = ["יאזניה", "בן", "עזר", "ואת", "פלטיהו", "בן", "בניהו", "שרי", "העם"]) ∧
    (jaazaniah[1]? = pelatiah[1]? ∧ jaazaniah[2]? ≠ pelatiah[2]? ∧ (pick swap = («azzur-father-of-jaazaniah»,«benaiah-father-of-pelatiah») ↔ swap = false)) := by
  refine ⟨by decide, ?_⟩
  cases swap <;> decide

theorem twoNamedAmongMany (n : Nat) :
    (inPassage «jaazaniah-son-of-azzur» = true ∧
     inPassage «pelatiah-son-of-benaiah» = true ∧
     (words.drop 19).take 13 = ["עשרים", "וחמשה", "איש", "ואראה", "בתוכם", "את", "יאזניה", "בן", "עזר", "ואת", "פלטיהו", "בן", "בניהו"]) ∧
    (n + [«jaazaniah-son-of-azzur»,«pelatiah-son-of-benaiah»].length = 25 ↔ n = 23) := by
  refine ⟨by decide, ?_⟩
  simp <;> omega

end Talmud.TwoPrincesAtTheEasternGate
