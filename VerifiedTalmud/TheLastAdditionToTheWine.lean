import VerifiedTalmud.Catalog
/-! 73a:13. Assume the specified case with water sufficient against the libation wine if considered by itself. Compare the two orders on 73b, placing either the forbidden wine or the permitted wine last. His response in the next paragraph allows even the addition of forbidden wine last. Keep the quantities and the pitcher of water fixed. -/
namespace Talmud.TheLastAdditionToTheWine
open Catalog

def words : List String := ["איתמר", "יין", "נסך", "שנפל", "לבור", "ונפל", "שם", "קיתון", "של", "מים"]

def context73bp1 : List String := ["אמר", "חזקיה", "הגדילו", "באיסור", "אסור", "הגדילו", "בהיתר", "מותר"]
def context73bp2 : List String := ["ורבי", "יוחנן", "אמר", "אפי'", "הגדילו", "באיסור", "מותר"]
def permitted (yohanan forbiddenLast : Bool) := yohanan || !forbiddenLast
def inPassage (p : Person) : Bool :=
  if p = «hizkiyah-b-hiyya» then decide ((context73bp1.drop 0).take 2 = ["אמר", "חזקיה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context73bp2.drop 0).take 2 = ["ורבי", "יוחנן"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     (words.drop 1).take 4 = ["יין", "נסך", "שנפל", "לבור"] ∧
     (words.drop 7).take 3 = ["קיתון", "של", "מים"]) ∧
    (((context73bp1.drop 2).take 6 = ["הגדילו", "באיסור", "אסור", "הגדילו", "בהיתר", "מותר"]) ∧ (permitted false f = true ↔ f = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f : Bool) :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 1).take 9 = ["יין", "נסך", "שנפל", "לבור", "ונפל", "שם", "קיתון", "של", "מים"]) ∧
    (((context73bp1.drop 2).take 6 = ["הגדילו", "באיסור", "אסור", "הגדילו", "בהיתר", "מותר"] ∧ (context73bp2.drop 3).take 4 = ["אפי'", "הגדילו", "באיסור", "מותר"]) ∧ (permitted true f ≠ permitted false f ↔ f = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.TheLastAdditionToTheWine
