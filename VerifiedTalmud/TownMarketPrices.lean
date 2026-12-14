import VerifiedTalmud.Catalog
/-! 72b:10. A true flag marks a market whose prices are fixed. Rabbi Assi limits Rabbi Yoḥanan’s ruling to small-town markets. Rabbi Zeira’s question concerns a large market. Under the answer, two markets differ exactly when their price stability differs. -/
namespace Talmud.TownMarketPrices
open Catalog

def words : List String := ["גמ׳", "אמר", "ר'", "אסי", "אמר", "ר'", "יוחנן", "אין", "פוסקין", "על", "שער", "שבשוק", "אמר", "ליה", "ר'", "זירא", "לר'", "אסי", "אמר", "ר'", "יוחנן", "אפי'", "כדורמוס", "הזה", "אמר", "ליה", "לא", "אמר", "ר'", "יוחנן", "אלא", "בשוק", "של", "עיירות", "דלא", "קביעי", "תרעייהו"]

abbrev mayContract (stable : Bool) := stable

def inPassage (p : Person) : Bool :=
  if p = «rabbi-assi» then decide ((words.drop 3).take 1 = ["אסי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 6).take 1 = ["יוחנן"]) else
  if p = «rav-zera» then decide ((words.drop 15).take 1 = ["זירא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 31).take 6 = ["בשוק", "של", "עיירות", "דלא", "קביעי", "תרעייהו"]) ∧
    (mayContract s = false ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 7).take 5 = ["אין", "פוסקין", "על", "שער", "שבשוק"] ∧
     (words.drop 22).take 2 = ["כדורמוס", "הזה"]) ∧
    (mayContract a ≠ mayContract b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.TownMarketPrices
