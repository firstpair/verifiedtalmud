import VerifiedTalmud.Catalog
/-! 113b:1. The flag says whether the buyer is a gentile. Be exact with the buyer. -/
namespace Talmud.ReckonWithTheBuyer
open Catalog

def words : List String := ["שלא", "ימשכנו", "ויצא", "יכול", "יגלום", "עליו", "ת\"ל", "(ויקרא", "כה,", "נ)", "וחשב", "עם", "קונהו", "ידקדק", "עם", "קונהו"]

abbrev mayDeceive3322 (gentileBuyer : Bool) : Bool := false

theorem textualCase  :
    ((words.drop 0).take 3 = ["שלא", "ימשכנו", "ויצא"]) ∧
    (mayDeceive3322 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 13).take 3 = ["ידקדק", "עם", "קונהו"]) ∧
    (mayDeceive3322 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ReckonWithTheBuyer
