import VerifiedTalmud.Catalog
/-! 3b:3. Ordinary mourning only, before the exception for scholars. -/
namespace Talmud.ClappingAtBier
open Catalog

def words : List String := ["ודיחיד", "קל", "והתנן", "נשים", "במועד", "מענות", "אבל", "לא", "מטפחות", "ר'", "ישמעאל", "אומר", "אם", "היו", "סמוכות", "למטה", "מטפחות", "בראשי", "חדשים", "בחנוכה", "ובפורים", "מענות", "ומטפחות", "בזה", "ובזה", "אבל", "לא", "מקוננות"]

def clap (p : Person) (intermediate close : Bool) :=
  !intermediate || (decide (p = «rabbi-yishmael-b-elisha») && close)
theorem special (i c : Bool) : clap «rabbi-yishmael-b-elisha» i c ≠ !i ↔ i = true ∧ c = true := by
  cases i <;> cases c <;> decide
theorem narrow : (words.drop 14).take 3 = ["סמוכות","למטה","מטפחות"] ∧
    clap «rabbi-yishmael-b-elisha» true true = true ∧ clap «rabbi-yishmael-b-elisha» true false = false ∧ words.drop 25 = ["אבל","לא","מקוננות"] := by decide

end Talmud.ClappingAtBier
