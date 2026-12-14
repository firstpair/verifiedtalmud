import VerifiedTalmud.Catalog
/-! 77a:5. The flags say the vow concerns Shabbat, that there was time to dissolve it before Shabbat, and that the strict reading applies. Under the strict reading a vow that could have been dissolved earlier may not be dissolved on Shabbat. The Sages dissolved his vows on Shabbat even though there had been time while it was still day, so the strict reading is rejected; a vow not for Shabbat is not dissolved. Rav Zutra son of Rav Zeira is left unnamed because the catalog has no entry for him. -/
namespace Talmud.DissolvingVowsWithTimeBeforeShabbat
open Catalog

def words : List String := ["ונשאלין", "לנדרים", "שהן", "לצורך", "השבת", "איבעיא", "להו", "כשלא", "היה", "להם", "פנאי", "או", "דלמא", "כשהיה", "להם", "פנאי", "ת\"ש", "דאיזדקיקו", "ליה", "רבנן", "לבריה", "דרב", "זוטרא", "בריה", "דרב", "זעירא", "אפילו", "בנדרים", "שהיה", "להם", "פנאי", "מבעוד", "יום"]

abbrev mayDissolve (forShabbat hadTime strictReading : Bool) := forShabbat && (!strictReading || !hadTime)

theorem textualCase (s : Bool) :
    ((words.drop 7).take 9 = ["כשלא", "היה", "להם", "פנאי", "או", "דלמא", "כשהיה", "להם", "פנאי"]) ∧
    (mayDissolve true true s = !s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (h : Bool) :
    ((words.drop 26).take 7 = ["אפילו", "בנדרים", "שהיה", "להם", "פנאי", "מבעוד", "יום"]) ∧
    (mayDissolve true h false = true ∧ mayDissolve false h false = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.DissolvingVowsWithTimeBeforeShabbat
