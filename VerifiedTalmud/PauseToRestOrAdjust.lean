import VerifiedTalmud.Catalog
/-! 31b:1. Consider the proposed account of the stolen purse. A pause to adjust the load preserves continuity, like dragging for purposes of the exemption from payment. A pause to rest separates the events. Keep the initial lifting of the purse fixed and vary the purpose of the stop. This is the proposed internal distinction whose omission motivates an objection. -/
namespace Talmud.PauseToRestOrAdjust
open Catalog

def words : List String := ["פטור", "אדתני", "היה", "מגרר", "ויוצא", "מגרר", "ויוצא", "פטור", "נפלוג", "וניתני", "בדידה", "במה", "דברי'", "אמורים", "בעומד", "לפוש", "אבל", "לכתף", "פטור"]

def context31ap5 : List String := ["גופא", "אמר", "רבי", "אבין", "הזורק", "חץ", "מתחלת", "ארבע", "לסוף", "ארבע", "וקרע", "שיראין", "בהליכתו", "פטור", "שעקירה", "צורך", "הנחה", "היא", "מתיב", "רב", "ביבי", "בר", "אביי", "הגונב", "כיס", "בשבת", "חייב", "שכבר", "נתחייב", "בגניבה", "קודם", "שיבא", "לידי", "איסור", "סקילה", "היה", "מגרר", "ויוצא", "מגרר", "ויוצא", "פטור", "שהרי", "איסור", "שבת", "וגניבה", "באין", "כאחד"]
def context31ap9 : List String := ["עמד", "למאי", "אי", "לכתף", "אורחיה", "הוא", "אלא", "בעומד", "לפוש", "אבל", "לכתף", "מאי"]
inductive Motion where
  | rest | adjust | drag
  deriving DecidableEq
def pay (m : Motion) := m == .rest

theorem textualCase  :
    ((words.drop 0).take 8 = ["פטור", "אדתני", "היה", "מגרר", "ויוצא", "מגרר", "ויוצא", "פטור"]) ∧
    (((context31ap5.drop 41).take 6 = ["שהרי", "איסור", "שבת", "וגניבה", "באין", "כאחד"] ∧ (context31ap9.drop 2).take 4 = ["אי", "לכתף", "אורחיה", "הוא"]) ∧ (pay .adjust = pay .drag ∧ pay .drag = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 11 = ["נפלוג", "וניתני", "בדידה", "במה", "דברי'", "אמורים", "בעומד", "לפוש", "אבל", "לכתף", "פטור"]) ∧
    (((context31ap5.drop 41).take 6 = ["שהרי", "איסור", "שבת", "וגניבה", "באין", "כאחד"] ∧ (context31ap9.drop 2).take 4 = ["אי", "לכתף", "אורחיה", "הוא"]) ∧ (pay .rest = true ∧ pay .adjust = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PauseToRestOrAdjust
