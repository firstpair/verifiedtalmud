import VerifiedTalmud.Catalog
/-! 10a:9. Yitzhak reads the final verb about living as the basis for the further obligation. The gloss begins with an instruction to act for the refugee and ends with the objective of making life possible. -/
namespace Talmud.YitzhaksReadingOfLifeInRefuge
open Catalog

def words : List String := ["א\"ר", "יצחק", "מאי", "קרא", "(דברים", "ד,", "מב)", "ונס", "אל", "אחת", "מן", "הערים", "האל", "וחי", "עביד", "ליה", "מידי", "דתהוי", "ליה", "חיותא"]

abbrev arrival146 := (words.drop 7).take 7
abbrev provision146 := words.drop 14

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 0).take 2 = ["א\"ר", "יצחק"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 0).take 4 = ["א\"ר", "יצחק", "מאי", "קרא"] ∧
     (words.drop 7).take 7 = ["ונס", "אל", "אחת", "מן", "הערים", "האל", "וחי"]) ∧
    (arrival146.take 2 = ["ונס","אל"] ∧ arrival146.drop 6 = ["וחי"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 14).take 6 = ["עביד", "ליה", "מידי", "דתהוי", "ליה", "חיותא"]) ∧
    (provision146.take 3 = ["עביד","ליה","מידי"] ∧ provision146.drop 3 = ["דתהוי","ליה","חיותא"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YitzhaksReadingOfLifeInRefuge
