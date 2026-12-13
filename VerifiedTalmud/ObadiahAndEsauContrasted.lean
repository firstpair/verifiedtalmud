import VerifiedTalmud.Catalog
/-! 39b:15. With good and bad conduct as the two values, refusing to imitate opposite examples forces opposite conduct for Obadiah and Esau in Rabbi Yitzḥak’s comparison. Without the quality of the example, failure to imitate can accompany either value of conduct. That missing information is supplied by the two households in the passage. -/
namespace Talmud.ObadiahAndEsauContrasted
open Catalog

def words : List String := ["אמר", "רבי", "יצחק", "אמר", "הקדוש", "ברוך", "הוא", "יבא", "עובדיהו", "הדר", "בין", "שני", "רשעים", "ולא", "למד", "ממעשיהם", "וינבא", "על", "עשו", "הרשע", "שדר", "בין", "שני", "צדיקים", "ולא", "למד", "ממעשיהם", "אמר", "אפרים", "מקשאה", "תלמידו", "של", "רבי", "מאיר", "משום", "רבי", "מאיר", "עובדיה", "גר", "אדומי", "היה", "והיינו", "דאמרי", "אינשי", "מיניה", "וביה", "אבא", "ניזיל", "ביה", "נרגא"]

def resists (model conduct : Bool) := model ≠ conduct

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 1).take 2 = ["רבי", "יצחק"]) else
  if p = «obadiah» then decide ((words.drop 8).take 1 = ["עובדיהו"]) else
  if p = «esau» then decide ((words.drop 18).take 1 = ["עשו"]) else
  false

theorem textualCase (o e : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     inPassage «obadiah» = true ∧
     inPassage «esau» = true ∧
     (words.drop 8).take 8 = ["עובדיהו", "הדר", "בין", "שני", "רשעים", "ולא", "למד", "ממעשיהם"] ∧
     (words.drop 18).take 9 = ["עשו", "הרשע", "שדר", "בין", "שני", "צדיקים", "ולא", "למד", "ממעשיהם"]) ∧
    (resists false o → resists true e → o = true ∧ e = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases e <;> simp [resists]

theorem consequence  :
    (inPassage «rabbi-yitzhak» = true ∧
     inPassage «obadiah» = true ∧
     inPassage «esau» = true ∧
     (words.drop 13).take 7 = ["ולא", "למד", "ממעשיהם", "וינבא", "על", "עשו", "הרשע"] ∧
     (words.drop 20).take 7 = ["שדר", "בין", "שני", "צדיקים", "ולא", "למד", "ממעשיהם"]) ∧
    (∀ c : Bool, ∃ x, resists x c) := by
  refine ⟨by decide, ?_⟩
  intro c
  exact ⟨!c, by cases c <;> simp [resists]⟩

end Talmud.ObadiahAndEsauContrasted
