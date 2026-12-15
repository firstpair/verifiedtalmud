import VerifiedTalmud.Catalog
/-! 135a:2–3. Unlike the foreleg, jaw and maw, the first shearing applies only to ewes and only to a numerous flock. The flag marks ewes; the numbers are the flock and the minimum that counts as numerous. Beit Shammai say two ewes, from “two sheep” in Isaiah; Beit Hillel say five (the Hebrew’s bracketed [חמש). With two ewes the duty falls under the first minimum and not under the second. -/
namespace Talmud.HowManySheepMakeAFlock
open Catalog

def paragraph2 : List String := ["חומר", "בזרוע", "ולחיים", "ובקבה", "מראשית", "הגז", "שהזרוע", "והלחיים", "והקבה", "נוהגין", "בבקר", "ובצאן", "במרובה", "ובמועט", "וראשית", "הגז", "אינו", "נוהג", "אלא", "ברחלות", "ואינו", "נוהג", "אלא", "במרובה"]
def paragraph3 : List String := ["וכמה", "הוא", "מרובה", "ב\"ש", "אומרים", "שתי", "רחלות", "שנאמר", "(ישעיהו", "ז,", "כא)", "יחיה", "איש", "עגלת", "בקר", "ושתי", "צאן", "וב\"ה", "אומרים", "[חמש", "שנאמר", "(שמואל", "א", "כה,", "יח)", "חמש", "צאן", "עשויות"]

def words : List String := paragraph2 ++ paragraph3
abbrev fleeceDue (ewes : Bool) (flock minimum : Nat) : Bool := ewes && decide (minimum ≤ flock)

theorem textualCase  :
    ((words.drop 20).take 4 = ["ואינו", "נוהג", "אלא", "במרובה"]) ∧
    (fleeceDue false 10 2 = false ∧ fleeceDue true 1 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 29).take 3 = ["שתי", "רחלות", "שנאמר"]) ∧
    (fleeceDue true 2 2 = true ∧ fleeceDue true 2 5 = false ∧ fleeceDue true 5 5 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HowManySheepMakeAFlock
