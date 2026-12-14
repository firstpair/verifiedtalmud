import VerifiedTalmud.Catalog
/-! 23a:9. The first flag selects the view of Rabbi Elazar son of Rabbi Shimon, the second a new garment. Following Rebbi, Abaye wore only an old garment. Following Rabbi Elazar son of Rabbi Shimon, Rava went out in a new red Roman garment. Only Rebbi’s view forbids a new one. -/
namespace Talmud.MourningGarmentOldOrNew
open Catalog

def words : List String := ["אביי", "נפיק", "בגרדא", "דסרבלא", "כרבי", "רבא", "נפיק", "בחימוצתא", "רומיתא", "סומקתא", "חדתי", "כרבי", "אלעזר", "בר'", "שמעון:"]

abbrev mayWear (elazarView newGarment : Bool) : Bool := elazarView || !newGarment

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 2 = ["אביי", "נפיק"]) else
  if p = «rabi» then decide ((words.drop 3).take 2 = ["דסרבלא", "כרבי"]) else
  if p = «rava» then decide ((words.drop 5).take 2 = ["רבא", "נפיק"]) else
  if p = «rabbi-elazar-b-shimon» then decide ((words.drop 11).take 2 = ["כרבי", "אלעזר"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 0).take 5 = ["אביי", "נפיק", "בגרדא", "דסרבלא", "כרבי"]) ∧
    (mayWear false false = true ∧ mayWear false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (e n : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 5).take 6 = ["רבא", "נפיק", "בחימוצתא", "רומיתא", "סומקתא", "חדתי"]) ∧
    (mayWear true n = true ∧ (mayWear e n = false ↔ e = false ∧ n = true)) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases n <;> decide

end Talmud.MourningGarmentOldOrNew
