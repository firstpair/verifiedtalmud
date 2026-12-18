import VerifiedTalmud.Catalog
/-! 91a:13–16. Assume whole dinars. At exactly the two settlements the sons divide equally. With one extra dinar each group first takes its own mother’s settlement. Use only the court value of property held. Compare it to the hypothetical total that counts both proposed additions. -/
namespace Talmud.TheCourtValuesTheSurplus
open Catalog

def paragraph13 : List String := ["מתני׳", "מי", "שהיה", "נשוי", "שתי", "נשים", "ומתו", "ואחר", "כך", "מת", "הוא", "ויתומים", "מבקשין", "כתובת", "אמן", "ואין", "שם", "אלא", "שתי", "כתובות", "חולקין", "בשוה"]
def paragraph14 : List String := ["היה", "שם", "מותר", "דינר", "אלו", "נוטלים", "כתובת", "אמן", "ואלו", "נוטלים", "כתובת", "אמן"]
def paragraph15 : List String := ["אם", "אמרו", "יתומים", "אנחנו", "מעלים", "על", "נכסי", "אבינו", "יפה", "דינר", "כדי", "שיטלו", "כתובת", "אמן", "אין", "שומעין", "להן", "אלא", "שמין", "את", "הנכסים", "בבית", "דין"]
def paragraph16 : List String := ["היו", "שם", "נכסים", "בראוי", "אינן", "כבמוחזק"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16
abbrev separate1294 (first second held : Nat) := first + second + 1 ≤ held
abbrev appraisal1294 (held _proposedIncrease _expected : Nat) := held

theorem textualCase (a b h : Nat) :
    ((words.drop 15).take 7 = ["ואין", "שם", "אלא", "שתי", "כתובות", "חולקין", "בשוה"] ∧
     (words.drop 22).take 4 = ["היה", "שם", "מותר", "דינר"]) ∧
    ((¬ separate1294 a b h ∧ separate1294 a b (h + 1)) ↔ h = a + b) := by
  refine ⟨by decide, ?_⟩
  unfold separate1294
  omega

theorem consequence (a b h i e : Nat) :
    ((words.drop 48).take 9 = ["אין", "שומעין", "להן", "אלא", "שמין", "את", "הנכסים", "בבית", "דין"] ∧
     (words.drop 57).take 6 = ["היו", "שם", "נכסים", "בראוי", "אינן", "כבמוחזק"]) ∧
    (a + b = h → 0 < i + e → ¬ separate1294 a b (appraisal1294 h i e) ∧ separate1294 a b (h + i + e)) := by
  refine ⟨by decide, ?_⟩
  unfold separate1294 appraisal1294
  omega

end Talmud.TheCourtValuesTheSurplus
