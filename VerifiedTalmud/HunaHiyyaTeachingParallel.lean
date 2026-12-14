import VerifiedTalmud.Catalog
/-! 25a:19. Read each name immediately before the repeated three-word description in the burial discussion. The second statement starts five tokens after the first. Only the closing word follows the second three-word description. -/
namespace Talmud.HunaHiyyaTeachingParallel
open Catalog

def words : List String := ["אמרי", "היכא", "נינחיה", "רב", "הונא", "ריבץ", "תורה", "בישראל", "ור'", "חייא", "ריבץ", "תורה", "בישראל", "הוה"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 5).take 3).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 4).take 1 = ["הונא"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 9).take 1 = ["חייא"]) else
  false

theorem textualCase  :
    (inPassage «rav-huna» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 3).take 5 = ["רב", "הונא", "ריבץ", "תורה", "בישראל"] ∧
     (words.drop 9).take 4 = ["חייא", "ריבץ", "תורה", "בישראל"]) ∧
    (hits.map (fun n => letters (words.getD (n-1) "")) = ["הונא","חייא"].map letters) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-huna» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 1).take 2 = ["היכא", "נינחיה"] ∧
     (words.drop 10).take 4 = ["ריבץ", "תורה", "בישראל", "הוה"]) ∧
    (2 < hits.headD 0 ∧ hits.headD 0 + 5 = hits.reverse.headD 0 ∧ hits.reverse.headD 0 + 4 = words.length) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HunaHiyyaTeachingParallel
