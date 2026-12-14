import VerifiedTalmud.Catalog
/-! 20b:6. A true first flag is the diagnosis of blood of longing. The second flag is what the woman reported to Rabbi Ami. The diagnosis and her account agree. The model does not explain how the diagnosis was reached. -/
namespace Talmud.BloodOfLongingDiagnosis
open Catalog

def words : List String := ["ואמאי", "קרו", "ליה", "מרא", "דארעא", "דישראל", "דההיא", "אתתא", "דאייתא", "דמא", "לקמיה", "דרבי", "אלעזר", "הוה", "יתיב", "רבי", "אמי", "קמיה", "ארחיה", "אמר", "לה", "האי", "דם", "חימוד", "הוא", "בתר", "דנפקה", "אטפל", "לה", "רבי", "אמי", "אמרה", "ליה", "בעלי", "היה", "בדרך", "וחמדתיו", "קרי", "עליה", "(תהלים", "כה,", "יד)", "סוד", "ה'", "ליראיו"]

abbrev confirmed (diagnosis report : Bool) := diagnosis == report

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 12).take 1 = ["אלעזר"]) else
  if p = «rabbi-ammi» then decide ((words.drop 16).take 1 = ["אמי"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-ammi» = true ∧
     (words.drop 21).take 4 = ["האי", "דם", "חימוד", "הוא"]) ∧
    (confirmed true r = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (d r : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-ammi» = true ∧
     (words.drop 33).take 4 = ["בעלי", "היה", "בדרך", "וחמדתיו"]) ∧
    (confirmed d r = true ↔ d = r) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases r <;> decide

end Talmud.BloodOfLongingDiagnosis
