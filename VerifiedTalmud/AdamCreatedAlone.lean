import VerifiedTalmud.Catalog
/-! 38a:8–9. The first flag marks a righteous ancestor, the second that a single man was created. With one first man, neither the righteous nor the wicked can claim separate descent. Even now, with one ancestor, families quarrel; had two been created, the strife would be greater still. -/
namespace Talmud.AdamCreatedAlone
open Catalog

def paragraph8 : List String := ["לפיכך", "כו':", "תנו", "רבנן", "אדם", "יחידי", "נברא", "ומפני", "מה", "שלא", "יהו", "המינים", "אומרין", "הרבה", "רשויות", "בשמים", "דבר", "אחר", "מפני", "הצדיקים", "ומפני", "הרשעים", "שלא", "יהו", "הצדיקים", "אומרים", "אנו", "בני", "צדיק", "ורשעים", "אומרים", "אנו", "בני", "רשע"]
def paragraph9 : List String := ["דבר", "אחר", "מפני", "המשפחות", "שלא", "יהו", "משפחות", "מתגרות", "זו", "בזו", "ומה", "עכשיו", "שנברא", "יחיד", "מתגרות", "נבראו", "שנים", "על", "אחת", "כמה", "וכמה", "דבר", "אחר", "מפני", "הגזלנין", "ומפני", "החמסנין", "ומה", "עכשיו", "שנברא", "יחידי", "גוזלין", "וחומסין", "נבראו", "שנים", "על", "אחת", "כמה", "וכמה:"]

def words : List String := paragraph8 ++ paragraph9
abbrev claimRighteousSire (righteous createdOne : Bool) : Bool := righteous && !createdOne
abbrev strife (ancestors now : Nat) : Nat := now + ancestors - 1

theorem textualCase (r : Bool) :
    ((words.drop 29).take 5 = ["ורשעים", "אומרים", "אנו", "בני", "רשע"]) ∧
    (claimRighteousSire r true = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (now : Nat) :
    ((words.drop 44).take 11 = ["ומה", "עכשיו", "שנברא", "יחיד", "מתגרות", "נבראו", "שנים", "על", "אחת", "כמה", "וכמה"]) ∧
    (now < strife 2 now ∧ strife 1 now = now) := by
  refine ⟨by decide, ?_⟩
  unfold strife
  omega

end Talmud.AdamCreatedAlone
