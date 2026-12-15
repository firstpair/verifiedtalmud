import VerifiedTalmud.Catalog
/-! 128a:20. Rabbi Yirmeya cites the ruling that one who bows to half a gourd renders it forbidden. The flags mark bowing and a half. By Rabbi Yirmeya’s citation, the half bowed to is forbidden like a whole. -/
namespace Talmud.BowingToHalfAGourd
open Catalog

def words : List String := ["אמר", "רבי", "ירמיה", "הרי", "אמרו", "המשתחוה", "לחצי", "דלעת", "אסרה", "בעי", "ר'", "ירמיה"]

abbrev forbiddenByBowing (bowedTo half : Bool) : Bool := bowedTo

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 1).take 2 = ["רבי", "ירמיה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 5).take 4 = ["המשתחוה", "לחצי", "דלעת", "אסרה"]) ∧
    (forbiddenByBowing true true = true ∧ forbiddenByBowing false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (h : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 0).take 5 = ["אמר", "רבי", "ירמיה", "הרי", "אמרו"]) ∧
    (forbiddenByBowing true h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.BowingToHalfAGourd
