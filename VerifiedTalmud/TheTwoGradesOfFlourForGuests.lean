import VerifiedTalmud.Catalog
/-! 87a:4. The aligned explanation associates ordinary flour with Sarah’s proposal and finer flour with Abraham’s request. The numbers rank the grades in this interpretation of the scene. The comparison does not establish a generalization about men and women. -/
namespace Talmud.TheTwoGradesOfFlourForGuests
open Catalog

def words : List String := ["כתיב", "(בראשית", "יח,", "ו)", "קמח", "וכתיב", "סלת", "א\"ר", "יצחק", "מכאן", "שהאשה", "צרה", "עיניה", "באורחים", "יותר", "מן", "האיש"]

abbrev offers547 (abraham : Bool) := if abraham then ("סלת",2) else ("קמח",1)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 7).take 2 = ["א\"ר", "יצחק"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 4).take 3 = ["קמח", "וכתיב", "סלת"]) ∧
    ((offers547 false).1 = "קמח" ∧ (offers547 true).1 = "סלת") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 9).take 8 = ["מכאן", "שהאשה", "צרה", "עיניה", "באורחים", "יותר", "מן", "האיש"]) ∧
    ((offers547 false).2 < (offers547 true).2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheTwoGradesOfFlourForGuests
