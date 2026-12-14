import VerifiedTalmud.Catalog
/-! 50b:6. Check the introductory statement, the consistency formula and the attribution of the underlying rule. The third mention comes directly before the masculine noun. Read the judgments two words after each noun in the second half of the statement. -/
namespace Talmud.PappaMarshFowl
open Catalog

def words : List String := ["רב", "פפא", "אמר", "תרנגולתא", "דאגמא", "הואי", "רב", "פפא", "לטעמיה", "דאמר", "רב", "פפא", "תרנגול", "דאגמא", "אסור", "תרנגולתא", "דאגמא", "שריא"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 0).take 2).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula

def endings := hits.map fun i => letters (words.getD (i+2) "")

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 1).take 1 = ["פפא"]) else
  false

theorem textualCase  :
    (inPassage «rav-pappa» = true ∧
     (words.drop 0).take 6 = ["רב", "פפא", "אמר", "תרנגולתא", "דאגמא", "הואי"] ∧
     (words.drop 6).take 3 = ["רב", "פפא", "לטעמיה"]) ∧
    (hits.length = 3 ∧ endings = [letters "אמר", letters "לטעמיה", letters "תרנגול"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-pappa» = true ∧
     (words.drop 9).take 9 = ["דאמר", "רב", "פפא", "תרנגול", "דאגמא", "אסור", "תרנגולתא", "דאגמא", "שריא"]) ∧
    (letters (words.getD 14 "") = letters "אסור" ∧ letters (words.getD 17 "") = letters "שריא") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PappaMarshFowl
