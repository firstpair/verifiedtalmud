import VerifiedTalmud.Catalog
/-! 77b:10–11. The first flag marks the plot under sale, the second the seller’s whole estate. On his reading the best and worst land are both within the plot. The first flag marks that the seller reneged; the second marks that the buyer sold cheaply to raise the money, which makes him like an injured party. -/
namespace Talmud.BestLandAfterReneging
open Catalog

def paragraph10 : List String := ["א\"ר", "נחמן", "בר", "יצחק", "מעידית", "שבה", "ומזיבורית", "שבה"]
def paragraph11 : List String := ["רב", "אחא", "בריה", "דרב", "איקא", "אמר", "אפי'", "תימא", "מעידית", "דנכסיו", "סתם", "מאן", "דזבין", "ארעא", "באלפא", "זוזי", "אוזולי", "מוזיל", "ומזבין", "נכסי'", "והוה", "ליה", "כניזק", "ותנן", "הניזקין", "שמין", "להן", "בעידית"]

def words : List String := paragraph10 ++ paragraph11
abbrev plotOnly (namedPlot allEstates : Bool) := namedPlot && !allEstates
abbrev collectsFromBest (reneged soldCheaply : Bool) := reneged && soldCheaply

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 1).take 4 = ["נחמן", "בר", "יצחק", "מעידית"]) else
  if p = «rav-aha-b-rav-iqa» then decide ((words.drop 8).take 5 = ["רב", "אחא", "בריה", "דרב", "איקא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rav-aha-b-rav-iqa» = true ∧
     (words.drop 4).take 4 = ["מעידית", "שבה", "ומזיבורית", "שבה"]) ∧
    (plotOnly true a = !a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (c : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rav-aha-b-rav-iqa» = true ∧
     (words.drop 28).take 8 = ["והוה", "ליה", "כניזק", "ותנן", "הניזקין", "שמין", "להן", "בעידית"]) ∧
    (collectsFromBest true c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.BestLandAfterReneging
