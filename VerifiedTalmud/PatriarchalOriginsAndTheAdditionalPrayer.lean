import VerifiedTalmud.Catalog
/-! 26b:14. Track availability of a basis for the prayer. The two grounds can coexist. For Musaf the challenge assumes no corresponding patriarchal institution. Test the effect of a sacrificial basis. -/
namespace Talmud.PatriarchalOriginsAndTheAdditionalPrayer
open Catalog

def words : List String := ["נימא", "תיהוי", "תיובתיה", "דר'", "יוסי", "בר'", "חנינא", "אמר", "לך", "ר'", "יוסי", "בר'", "חנינא", "לעולם", "אימא", "לך", "תפלות", "אבות", "תקנום", "ואסמכינהו", "רבנן", "אקרבנות", "דאי", "לא", "תימא", "הכי", "תפלת", "מוסף", "לר'", "יוסי", "בר'", "חנינא", "מאן", "תקנה", "אלא", "תפלות", "אבות", "תקנום", "ואסמכינהו", "רבנן", "אקרבנות:"]

abbrev supported55 (patriarch offering : Bool) := patriarch || offering
abbrev originOnly55 (patriarch _offering : Bool) := patriarch

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 4).take 3 = ["יוסי", "בר'", "חנינא"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 16).take 6 = ["תפלות", "אבות", "תקנום", "ואסמכינהו", "רבנן", "אקרבנות"]) ∧
    (supported55 true o = true ∧ originOnly55 true o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (o : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 26).take 8 = ["תפלת", "מוסף", "לר'", "יוסי", "בר'", "חנינא", "מאן", "תקנה"]) ∧
    (supported55 false o ≠ originOnly55 false o ↔ o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.PatriarchalOriginsAndTheAdditionalPrayer
