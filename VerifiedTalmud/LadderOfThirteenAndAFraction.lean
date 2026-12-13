import VerifiedTalmud.Catalog
/-! 78a:12. For the wall of ten, Rav Yehuda reports Shmuel’s requirement of fourteen. Rav Yosef allows more than thirteen. Measuring in common subdivisions, the two readings differ exactly in the open interval. When the ladder length is an integral number of the original units, both tests agree. Once units admit at least two subdivisions, a single subdivision beyond thirteen separates the tests. -/
namespace Talmud.LadderOfThirteenAndAFraction
open Catalog

def words : List String := ["אמר", "רב", "יהודה", "אמר", "שמואל", "כותל", "עשרה", "צריך", "סולם", "ארבעה", "עשר", "להתירו", "רב", "יוסף", "אמר", "אפילו", "שלשה", "עשר", "ומשהו"]

def long (n unit : Nat) := 14*unit ≤ n
def shorter (n unit : Nat) := 13*unit < n

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 1).take 2 = ["רב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 4).take 1 = ["שמואל"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 12).take 2 = ["רב", "יוסף"]) else
  false

theorem textualCase (n u : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 5).take 7 = ["כותל", "עשרה", "צריך", "סולם", "ארבעה", "עשר", "להתירו"] ∧
     (words.drop 12).take 7 = ["רב", "יוסף", "אמר", "אפילו", "שלשה", "עשר", "ומשהו"]) ∧
    (0 < u → ((shorter n u ∧ ¬ long n u) ↔ 13*u < n ∧ n < 14*u)) := by
  refine ⟨by decide, ?_⟩
  unfold shorter long
  omega

theorem consequence (n u : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 9).take 3 = ["ארבעה", "עשר", "להתירו"] ∧
     (words.drop 16).take 3 = ["שלשה", "עשר", "ומשהו"]) ∧
    ((long n 1 ↔ shorter n 1) ∧ (2 ≤ u → shorter (13*u+1) u ∧ ¬ long (13*u+1) u)) := by
  refine ⟨by decide, ?_⟩
  unfold long shorter
  omega

end Talmud.LadderOfThirteenAndAFraction
