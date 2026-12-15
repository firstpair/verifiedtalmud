import VerifiedTalmud.Catalog
/-! 4b:19–22. The alternative invokes Rav Ashi’s derivation. The following question concerns other peace offerings. The objection distinguishes the ram by accompanying offerings. The final reading extends the owner-intention requirement to all peace offerings. -/
namespace Talmud.FromTheNaziritesRamToAllPeaceOfferings
open Catalog

def paragraph19 : List String := ["איבעית", "אימא", "זריקה", "מדרב", "אשי", "נפקא"]
def paragraph20 : List String := ["אשכחן", "איל", "נזיר", "שאר", "שלמים", "מנלן"]
def paragraph21 : List String := ["וכי", "תימא", "נילף", "מאיל", "נזיר", "מה", "לאיל", "נזיר", "שכן", "יש", "עמהן", "דמים", "אחרים"]
def paragraph22 : List String := ["א\"כ", "נכתוב", "שלמי", "מאי", "שלמים", "לרבות", "כל", "שלמים"]

def words : List String := paragraph19 ++ paragraph20 ++ paragraph21 ++ paragraph22
abbrev route := paragraph19.drop 3
abbrev covered (inclusive nazir : Bool) := inclusive || nazir

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 3).take 2 = ["מדרב", "אשי"]) else
  false

theorem textualCase  :
    (inPassage «rav-ashi» = true ∧
     (words.drop 0).take 6 = ["איבעית", "אימא", "זריקה", "מדרב", "אשי", "נפקא"] ∧
     (words.drop 6).take 6 = ["אשכחן", "איל", "נזיר", "שאר", "שלמים", "מנלן"]) ∧
    (route = ["מדרב","אשי","נפקא"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 17).take 8 = ["מה", "לאיל", "נזיר", "שכן", "יש", "עמהן", "דמים", "אחרים"] ∧
     (words.drop 25).take 8 = ["א\"כ", "נכתוב", "שלמי", "מאי", "שלמים", "לרבות", "כל", "שלמים"]) ∧
    (covered true n ≠ covered false n ↔ n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.FromTheNaziritesRamToAllPeaceOfferings
