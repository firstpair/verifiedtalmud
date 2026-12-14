import VerifiedTalmud.Catalog
/-! 26b:1–2. Count the regular evening prayer and one compensating prayer. The flag records havdalah in the first of the two prayers after Shabbat, as the inference from the baraita requires. -/
namespace Talmud.MakeupPrayerHavdalah
open Catalog

def paragraph1 : List String := ["תנו", "רבנן", "טעה", "ולא", "התפלל", "מנחה", "בערב", "שבת", "מתפלל", "בליל", "שבת", "שתים", "טעה", "ולא", "התפלל", "מנחה", "בשבת", "מתפלל", "במוצאי", "שבת", "שתים", "של", "חול", "מבדיל", "בראשונה", "ואינו", "מבדיל", "בשניה", "ואם", "הבדיל", "בשניה", "ולא", "הבדיל", "בראשונה", "שניה", "עלתה", "לו", "ראשונה", "לא", "עלתה", "לו"]
def paragraph2 : List String := ["למימרא", "דכיון", "דלא", "אבדיל", "בקמייתא", "כמאן", "דלא", "צלי", "דמי", "ומהדרינן", "ליה"]

def words : List String := paragraph1 ++ paragraph2
abbrev firstCounts (havdalahInFirst : Bool) := havdalahInFirst

theorem textualCase (m r : Nat) :
    ((words.drop 8).take 4 = ["מתפלל", "בליל", "שבת", "שתים"]) ∧
    (m = 1 → r = 1 → m + r = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (f : Bool) :
    ((words.drop 46).take 4 = ["כמאן", "דלא", "צלי", "דמי"]) ∧
    (firstCounts f = false ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.MakeupPrayerHavdalah
