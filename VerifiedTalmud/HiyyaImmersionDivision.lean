import VerifiedTalmud.Catalog
/-! 6b:3. Read the timing words immediately following the two occurrences of the immersion formula. The first forms part of a compound description, the second opens the night group. -/
namespace Talmud.HiyyaImmersionDivision
open Catalog

def words : List String := ["ת\"ש", "דתני", "רבי", "חייא", "הזב", "והזבה", "והמצורע", "והמצורעת", "ובועל", "נדה", "וטמא", "מת", "טבילתן", "ביום", "נדה", "ויולדת", "טבילתן", "בלילה", "תיובתא"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 12).take 1).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya» then decide ((words.drop 3).take 1 = ["חייא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-chiyya» = true ∧
     (words.drop 8).take 6 = ["ובועל", "נדה", "וטמא", "מת", "טבילתן", "ביום"] ∧
     (words.drop 14).take 4 = ["נדה", "ויולדת", "טבילתן", "בלילה"]) ∧
    (hits.map (fun i => letters (words.getD (i+1) "")) = [letters "ביום", letters "בלילה"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-chiyya» = true ∧
     (words.drop 8).take 4 = ["ובועל", "נדה", "וטמא", "מת"] ∧
     (words.drop 14).take 2 = ["נדה", "ויולדת"]) ∧
    (9 < hits.headD 0 ∧ hits.headD 0 < 14 ∧ 14 < hits.reverse.headD 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HiyyaImmersionDivision
