import VerifiedTalmud.Catalog
/-! 92a:1–4. Buyer denotes Reuven on repurchase. Compare an unrestricted warranty with Rava’s exclusion of the buyer’s own debt. Use the explicit treatment of Yaakov’s debt as a third-party debt. The names in the example label hypothetical parties. -/
namespace Talmud.WarrantyAfterAFieldIsSoldBack
open Catalog

def paragraph1 : List String := ["ואתא", "בעל", "חוב", "דראובן", "וקטריף", "ליה", "מיניה", "דינא", "הוא", "דאזיל", "שמעון", "ומפצי", "ליה"]
def paragraph2 : List String := ["א\"ל", "רבא", "נהי", "דאחריות", "דעלמא", "קביל", "עליה", "אחריות", "דנפשיה", "מי", "קביל", "עליה"]
def paragraph3 : List String := ["ומודה", "רבא", "בראובן", "שירש", "שדה", "מיעקב", "ומכרה", "לשמעון", "שלא", "באחריות", "ואתא", "שמעון", "ומכרה", "לראובן", "באחריות", "ואתא", "בעל", "חוב", "דיעקב", "וקטריף", "ליה", "מיניה", "דינא", "הוא", "דאזיל", "שמעון", "ומפצי", "ליה", "מיניה"]
def paragraph4 : List String := ["מאי", "טעמא", "בעל", "חוב", "דיעקב", "כבעל", "חוב", "דעלמא", "דמי"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
inductive Debt where | buyer | father | other deriving DecidableEq
abbrev indemnifies (rava : Bool) (d : Debt) := !rava || d != .buyer

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 13).take 2 = ["א\"ל", "רבא"]) else
  false

theorem textualCase (d : Debt) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 4 = ["ואתא", "בעל", "חוב", "דראובן"] ∧
     (words.drop 16).take 9 = ["דאחריות", "דעלמא", "קביל", "עליה", "אחריות", "דנפשיה", "מי", "קביל", "עליה"]) ∧
    (indemnifies false d ≠ indemnifies true d ↔ d = .buyer) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (r : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 41).take 6 = ["בעל", "חוב", "דיעקב", "וקטריף", "ליה", "מיניה"] ∧
     (words.drop 56).take 7 = ["בעל", "חוב", "דיעקב", "כבעל", "חוב", "דעלמא", "דמי"]) ∧
    (indemnifies r .father = true ∧ indemnifies r .father = indemnifies r .other) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.WarrantyAfterAFieldIsSoldBack
