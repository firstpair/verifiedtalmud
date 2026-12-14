import VerifiedTalmud.Catalog
/-! 66a:12. The flags record preservation of the written and the oral Torah. This is the reply Rav Naḥman bar Yitzḥak says should have been given. Both parts are required. The restoration credited to Shimon ben Shataḥ is read as supplying the missing part. -/
namespace Talmud.WrittenAndOralTorah
open Catalog

def words : List String := ["אמר", "רב", "נחמן", "בר", "יצחק", "מיד", "נזרקה", "בו", "אפיקורסות", "דהוה", "ליה", "למימר", "תינח", "תורה", "שבכתב", "תורה", "שבעל", "פה", "מאי", "מיד", "ותוצץ", "הרעה", "על", "ידי", "אלעזר", "בן", "פועירה", "ויהרגו", "כל", "חכמי", "ישראל", "והיה", "העולם", "משתומם", "עד", "שבא", "שמעון", "בן", "שטח", "והחזיר", "את", "התורה", "ליושנה"]

abbrev torahKept (written oral : Bool) := written && oral

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 2).take 3 = ["נחמן", "בר", "יצחק"]) else
  if p = «eleazar-b-pahora» then decide ((words.drop 24).take 3 = ["אלעזר", "בן", "פועירה"]) else
  if p = «shimon-b-shetach» then decide ((words.drop 36).take 3 = ["שמעון", "בן", "שטח"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «eleazar-b-pahora» = true ∧
     inPassage «shimon-b-shetach» = true ∧
     (words.drop 12).take 7 = ["תינח", "תורה", "שבכתב", "תורה", "שבעל", "פה", "מאי"]) ∧
    (torahKept true o = o) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (w o : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «eleazar-b-pahora» = true ∧
     inPassage «shimon-b-shetach» = true ∧
     (words.drop 34).take 9 = ["עד", "שבא", "שמעון", "בן", "שטח", "והחזיר", "את", "התורה", "ליושנה"]) ∧
    (torahKept w o = true ↔ w = true ∧ o = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases o <;> decide

end Talmud.WrittenAndOralTorah
