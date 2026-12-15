import VerifiedTalmud.Catalog
/-! 4a:21. The flags mark that signs of puberty come and that she is an ailonit. The verse teaches that the sale of an ailonit is valid. Same flags. One might have tied the sale to the signs; the verse validates it when either holds. -/
namespace Talmud.SaleOfAnAilonitMaidservant
open Catalog

def words : List String := ["אלא", "אמר", "מר", "בר", "רב", "אשי", "לא", "נצרכה", "אלא", "לעיקר", "זבינא", "דאילונית", "סד\"א", "דאתיא", "סימני", "נערות", "הוי", "זבינא", "דלא", "אתיא", "סימני", "נערות", "לא", "הוי", "זבינה", "זבינא"]

abbrev saleValid (signsCome ailonit : Bool) : Bool := signsCome || ailonit

def inPassage (p : Person) : Bool :=
  if p = «mar-b-rav-ashi» then decide ((words.drop 2).take 4 = ["מר", "בר", "רב", "אשי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «mar-b-rav-ashi» = true ∧
     (words.drop 6).take 6 = ["לא", "נצרכה", "אלא", "לעיקר", "זבינא", "דאילונית"]) ∧
    (saleValid s true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s a : Bool) :
    (inPassage «mar-b-rav-ashi» = true ∧
     (words.drop 18).take 8 = ["דלא", "אתיא", "סימני", "נערות", "לא", "הוי", "זבינה", "זבינא"]) ∧
    (saleValid s a = true → (s = true ∨ a = true)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases a <;> decide

end Talmud.SaleOfAnAilonitMaidservant
