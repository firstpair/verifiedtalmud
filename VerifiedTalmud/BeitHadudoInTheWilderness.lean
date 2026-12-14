import VerifiedTalmud.Catalog
/-! 68b:10. A true flag marks the goat standing at Beit Ḥadudo. Combine Abaye’s two inferences: arrival at Beit Ḥadudo is arrival in the wilderness, and arrival in the wilderness completes the commandment. -/
namespace Talmud.BeitHadudoInTheWilderness
open Catalog

def words : List String := ["גמ׳", "אמר", "אביי", "ש\"מ", "בית", "חדודו", "במדבר", "קיימא", "והא", "קמ\"ל", "דקסבר", "רבי", "יהודה", "כיון", "שהגיע", "שעיר", "למדבר", "נעשית", "מצותו"]

abbrev inWilderness (atBeitHadudo : Bool) := atBeitHadudo
abbrev fulfilled (reachedWilderness : Bool) := reachedWilderness

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 2 = ["אמר", "אביי"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 11).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase (x : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 4).take 4 = ["בית", "חדודו", "במדבר", "קיימא"]) ∧
    (inWilderness true = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (h : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 13).take 6 = ["כיון", "שהגיע", "שעיר", "למדבר", "נעשית", "מצותו"]) ∧
    (fulfilled (inWilderness h) = true ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.BeitHadudoInTheWilderness
