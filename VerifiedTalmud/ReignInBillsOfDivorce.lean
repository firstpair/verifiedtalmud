import VerifiedTalmud.Catalog
/-! 80a:11–12. Ulla gives the reason as peace with the kingdom. The first flag marks that the reign is written, the second that the reason is peace with the kingdom. The Gemara asks this and answers that Rabbi Meir holds so of every change from the Sages’ formula. The first flag marks an omitted reign, the second that Rabbi Meir’s rule is followed. -/
namespace Talmud.ReignInBillsOfDivorce
open Catalog

def paragraph11 : List String := ["אמר", "עולא", "מפני", "מה", "תקינו", "מלכות", "בגיטין", "משום", "שלום", "מלכות"]
def paragraph12 : List String := ["ומשום", "שלום", "מלכות", "תצא", "והולד", "ממזר"]

def words : List String := paragraph11 ++ paragraph12
abbrev enactedForPeace (writesReign forPeace : Bool) := writesReign && forPeace
abbrev voidsGet (omitsReign meirRule : Bool) := omitsReign && meirRule

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 0).take 2 = ["אמר", "עולא"]) else
  false

theorem textualCase (w p : Bool) :
    (inPassage «ulla» = true ∧
     (words.drop 4).take 6 = ["תקינו", "מלכות", "בגיטין", "משום", "שלום", "מלכות"]) ∧
    (enactedForPeace w p = true ↔ (w = true ∧ p = true)) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases p <;> decide

theorem consequence (o m : Bool) :
    (inPassage «ulla» = true ∧
     (words.drop 10).take 6 = ["ומשום", "שלום", "מלכות", "תצא", "והולד", "ממזר"]) ∧
    (voidsGet o m = true ↔ (o = true ∧ m = true)) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases m <;> decide

end Talmud.ReignInBillsOfDivorce
