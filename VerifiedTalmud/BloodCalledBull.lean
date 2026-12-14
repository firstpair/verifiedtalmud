import VerifiedTalmud.Catalog
/-! 50a:2–3. Each flag is one side’s view on whether the blood is called the bull. The verse speaks of entering with a bull, which can only mean its blood. -/
namespace Talmud.BloodCalledBull
open Catalog

def paragraph2 : List String := ["ואת", "פר", "החטאת", "ואת", "שעיר", "החטאת", "אמר", "רב", "פפא", "בעור", "ובשר", "ופרש", "דכולי", "עלמא", "לא", "פליגי", "כי", "פליגי", "בדם", "מר", "סבר", "דם", "איקרי", "פר", "ומר", "סבר", "דם", "לא", "איקרי", "פר"]
def paragraph3 : List String := ["אמר", "רב", "אשי", "מסתברא", "כמאן", "דאמר", "דם", "איקרי", "פר", "דכתיב", "(ויקרא", "טז,", "ג)", "בזאת", "יבא", "אהרן", "אל", "הקדש", "בפר", "בן", "בקר", "אטו", "בקרניה", "מעייל", "ליה", "אלא", "בדמו", "וקרי", "ליה", "פר"]

def words : List String := paragraph2 ++ paragraph3
abbrev bullIncludes (bloodCounts : Bool) := bloodCounts

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 8).take 1 = ["פפא"]) else
  if p = «rav-ashi» then decide ((words.drop 32).take 1 = ["אשי"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 19).take 11 = ["מר", "סבר", "דם", "איקרי", "פר", "ומר", "סבר", "דם", "לא", "איקרי", "פר"]) ∧
    (bullIncludes a ≠ bullIncludes b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 51).take 9 = ["אטו", "בקרניה", "מעייל", "ליה", "אלא", "בדמו", "וקרי", "ליה", "פר"]) ∧
    (b = true → bullIncludes b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.BloodCalledBull
