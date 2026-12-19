import VerifiedTalmud.Catalog
/-! 20b:1–2. Kedar flock. Silenced. -/
namespace Talmud.KedarFlockForLeaning
open Catalog

def paragraph1 : List String := ["והביא", "כל", "צאן", "קדר", "שבירושלים", "והעמידן", "בעזרה", "ואמר", "כל", "מי", "שרוצה", "לסמוך", "יבא", "ויסמוך", "ואותו", "היום", "גברה", "ידן", "של", "בית", "הלל", "וקבעו", "הלכה", "כמותן", "ולא", "היה", "שם", "אדם", "שערער", "בדבר", "כלום:"]
def paragraph2 : List String := ["שוב", "מעשה", "בתלמיד", "אחד", "מתלמידי", "ב\"ה", "שהביא", "עולתו", "לעזרה", "לסמוך", "עליה", "מצאו", "תלמיד", "אחד", "מתלמידי", "ב\"ש", "אמר", "לו", "מה", "זו", "סמיכה", "אמר", "לו", "מה", "זו", "שתיקה", "שתקו", "בנזיפה", "והלך", "לו"]

def words : List String := paragraph1 ++ paragraph2
abbrev lean4845 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 5 = ["והביא", "כל", "צאן", "קדר", "שבירושלים"]) ∧
    (lean4845 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 49).take 8 = ["מה", "זו", "סמיכה", "אמר", "לו", "מה", "זו", "שתיקה"]) ∧
    (lean4845 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.KedarFlockForLeaning
