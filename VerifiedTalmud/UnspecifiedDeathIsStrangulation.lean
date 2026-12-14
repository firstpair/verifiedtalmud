import VerifiedTalmud.Catalog
/-! 84b:1–2. One who strikes his father or mother; the verse states death without the method, which the next theorem turns into strangulation. Every unspecified death in the Torah is strangulation. No sage is named in these paragraphs. -/
namespace Talmud.UnspecifiedDeathIsStrangulation
open Catalog

def paragraph1 : List String := ["מתני׳", "אלו", "הן", "הנחנקין", "המכה", "אביו", "ואמו", "וגונב", "נפש", "מישראל", "וזקן", "ממרא", "ע\"פ", "ב\"ד", "ונביא", "השקר", "והמתנבא", "בשם", "עבודת", "כוכבים", "והבא", "על", "אשת", "איש", "וזוממי", "בת", "כהן", "ובועלה:"]
def paragraph2 : List String := ["גמ׳", "מכה", "אביו", "ואמו", "מנלן", "דכתיב", "(שמות", "כא,", "טו)", "מכה", "אביו", "ואמו", "מות", "יומת", "וכל", "מיתה", "האמורה", "בתורה", "סתם", "אינה", "אלא", "חנק"]

def words : List String := paragraph1 ++ paragraph2
abbrev strangulation (deathStated methodSpecified : Bool) := deathStated && !methodSpecified

theorem textualCase (d : Bool) :
    ((words.drop 1).take 6 = ["אלו", "הן", "הנחנקין", "המכה", "אביו", "ואמו"]) ∧
    (strangulation true false = true ∧ strangulation d true = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (s : Bool) :
    ((words.drop 42).take 8 = ["וכל", "מיתה", "האמורה", "בתורה", "סתם", "אינה", "אלא", "חנק"]) ∧
    (strangulation true s = !s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.UnspecifiedDeathIsStrangulation
