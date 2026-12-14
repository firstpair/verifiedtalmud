import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 103a:6–7. The first flag marks a formal act of acquisition from the lender. Rav Naḥman’s rule of a loan “while it is good” is taken as the setting. The second flag marks returning the handle to the lender when the tool breaks. Rav Mari son of Rav Ashi, who adds it, has no catalog entry. -/
namespace Talmud.ReborrowWithAcquisition
open Catalog

def paragraph6 : List String := ["אמר", "רב", "מרי", "ברה", "דבת", "שמואל", "והוא", "דקני", "מיניה"]
def paragraph7 : List String := ["אמר", "רב", "מרי", "בריה", "דרב", "אשי", "ומהדר", "ליה", "קתיה"]

def words : List String := paragraph6 ++ paragraph7
abbrev mayReborrow (acquired handleReturned : Bool) := acquired && handleReturned

def inPassage (p : Person) : Bool :=
  if p = «rav-mari-son-of-shmuels-daughter» then decide ((words.drop 2).take 4 = ["מרי", "ברה", "דבת", "שמואל"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «rav-mari-son-of-shmuels-daughter» = true ∧
     (words.drop 6).take 3 = ["והוא", "דקני", "מיניה"]) ∧
    (mayReborrow k true = true ↔ k = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (h : Bool) :
    (inPassage «rav-mari-son-of-shmuels-daughter» = true ∧
     (words.drop 15).take 3 = ["ומהדר", "ליה", "קתיה"]) ∧
    (mayReborrow true h = true ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.ReborrowWithAcquisition
