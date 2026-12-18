import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 22a:10. For the first three groups in Daniel, Rabbi Yoḥanan reverses each group while Rav Ashi swaps the first two letters. The final form of mem is normalized here. On a three-letter group the two procedures agree exactly when all three letters are alike. -/
namespace Talmud.WritingOnWallPermutations
open Catalog

def words : List String := ["ושמואל", "אמר", "ממתוס", "ננקפי", "אאלרן", "ור'", "יוחנן", "אמר", "אנם", "אנם", "לקת", "ניסרפו", "רב", "אשי", "אמר", "נמא", "נמא", "קתל", "פורסין:"]

def swapFirst {α : Type} : List α → List α
  | a :: b :: t => b :: a :: t
  | xs => xs

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 6).take 1 = ["יוחנן"]) else
  if p = «rav-ashi» then decide ((words.drop 12).take 2 = ["רב", "אשי"]) else
  false


def participant (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 0).take 1 = ["ושמואל"]) else
  false

theorem textualCase  :
    (participant «shmuel-(amora)» = true) ∧
    ((inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 6).take 6 = ["יוחנן", "אמר", "אנם", "אנם", "לקת", "ניסרפו"] ∧
     (words.drop 12).take 7 = ["רב", "אשי", "אמר", "נמא", "נמא", "קתל", "פורסין:"]) ∧
    (let groups := ["מנא".toList,"מנא".toList,"תקל".toList]; groups.map List.reverse = ["אנמ".toList,"אנמ".toList,"לקת".toList] ∧ groups.map swapFirst = ["נמא".toList,"נמא".toList,"קתל".toList])) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b c : Char) :
    (participant «shmuel-(amora)» = true) ∧
    ((inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 8).take 3 = ["אנם", "אנם", "לקת"] ∧
     (words.drop 15).take 3 = ["נמא", "נמא", "קתל"]) ∧
    ([a,b,c].reverse = swapFirst [a,b,c] ↔ a = b ∧ b = c)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  simp [swapFirst]
  <;> grind

end Talmud.WritingOnWallPermutations
