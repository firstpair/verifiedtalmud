import VerifiedTalmud.Catalog
/-! 112b:8–9. A true flag means the ox is close, even with its head in a basket. Count the days between washing the garment and wearing it. -/
namespace Talmud.OxHeadAndEightDays
open Catalog

def paragraph8 : List String := ["תנא", "משמיה", "דרבי", "מאיר", "ריש", "תורא", "בדיקולא", "סק", "לאיגרא", "ושדי", "דרגא", "מתותך", "אמר", "רב", "ניזהא", "דתורא", "הן", "הן", "ניזהא", "דאריה", "זה", "זה", "ניזהא", "דגמלא", "דא", "דא", "ניזהא", "דארבא", "הילני", "הייא", "הילא", "והילוק", "הוליא"]
def paragraph9 : List String := ["אמר", "אביי", "עור", "דג", "וכוס", "חמין", "וביצים", "וכנים", "לבנים", "כולן", "קשין", "לדבר", "אחר", "עור", "מאן", "דגני", "אמשכא", "דצלא", "דג", "שיבוטא", "ביומי", "ניסן", "כוס", "שיורי", "כסא", "דהרסנא", "חמין", "חמימי", "דחמימי", "משדרו", "עילויה", "ביצים", "מאן", "דמדרך", "אקליפים", "כינים", "לבנים", "מאן", "דמחוור", "לבושיה", "ולא", "נטיר", "ליה", "תמניא", "יומי", "והדר", "לבוש", "לה", "בריין", "הנך", "כינים", "וקשין", "לדבר", "אחר"]

def words : List String := paragraph8 ++ paragraph9
abbrev climb (oxNear : Bool) := oxNear

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 3).take 1 = ["מאיר"]) else
  if p = «rav» then decide ((words.drop 12).take 3 = ["אמר", "רב", "ניזהא"]) else
  if p = «abaye» then decide ((words.drop 34).take 1 = ["אביי"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rav» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 4).take 5 = ["ריש", "תורא", "בדיקולא", "סק", "לאיגרא"]) ∧
    (climb n = true ↔ n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (d : Nat) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rav» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 73).take 5 = ["ולא", "נטיר", "ליה", "תמניא", "יומי"]) ∧
    (d < 8 ↔ d ≤ 7) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.OxHeadAndEightDays
