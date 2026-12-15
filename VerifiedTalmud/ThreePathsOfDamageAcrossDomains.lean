import VerifiedTalmud.Catalog
/-! 32b:2–5. Outwards means damage in public from private activity. Inwards reverses those roles. The two proposed reasons are crowd exposure and unauthorized activity. All three cases are included by the mishna. Test the coverage of the two proposed rationales. -/
namespace Talmud.ThreePathsOfDamageAcrossDomains
open Catalog

def paragraph2 : List String := ["מתני׳", "המבקע", "ברה\"ר", "והזיק", "ברה\"י", "ברה\"י", "והזיק", "ברה\"ר", "ברה\"י", "והזיק", "ברה\"י", "אחר", "חייב:"]
def paragraph3 : List String := ["גמ׳", "וצריכא", "דאי", "תנא", "המבקע", "ברה\"י", "והזיק", "ברה\"ר", "משום", "דשכיחי", "רבים", "אבל", "מרה\"ר", "לרה\"י", "דלא", "שכיחי", "רבים", "אימא", "לא"]
def paragraph4 : List String := ["ואי", "תנא", "מרה\"ר", "לרה\"י", "משום", "דמעיקרא", "שלא", "ברשות", "עביד", "אבל", "מרשות", "היחיד", "לרה\"ר", "דברשות", "עביד", "אימא", "לא"]
def paragraph5 : List String := ["ואי", "תנא", "הנך", "תרתי", "הא", "משום", "דשכיחי", "רבים", "והא", "משום", "דשלא", "ברשות", "אבל", "מרה\"י", "לרה\"י", "אחר", "דלא", "שכיחי", "רבים", "ומעיקרא", "ברשות", "אימא", "לא", "צריכא:"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5
inductive Path where | outwards | inwards | betweenPrivate deriving DecidableEq
abbrev crowd (p : Path) := p == .outwards
abbrev unauthorized (p : Path) := p == .inwards

theorem textualCase  :
    ((words.drop 18).take 6 = ["ברה\"י", "והזיק", "ברה\"ר", "משום", "דשכיחי", "רבים"] ∧
     (words.drop 34).take 7 = ["מרה\"ר", "לרה\"י", "משום", "דמעיקרא", "שלא", "ברשות", "עביד"]) ∧
    (crowd .outwards ≠ crowd .inwards ∧ unauthorized .outwards ≠ unauthorized .inwards) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Path) :
    ((words.drop 61).take 12 = ["אבל", "מרה\"י", "לרה\"י", "אחר", "דלא", "שכיחי", "רבים", "ומעיקרא", "ברשות", "אימא", "לא", "צריכא:"]) ∧
    (crowd p = false ∧ unauthorized p = false ↔ p = .betweenPrivate) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.ThreePathsOfDamageAcrossDomains
