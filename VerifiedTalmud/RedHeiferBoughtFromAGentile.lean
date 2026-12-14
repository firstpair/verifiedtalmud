import VerifiedTalmud.Catalog
/-! 23a:9–10. The first flag marks an animal bought from a gentile, the second an offering for which the Torah writes “take”, as it does for the red heifer. Rabbi Eliezer disqualifies every offering bought from a gentile, including those for which “take” is not written. Sheila is not identified in the catalog and is left out. -/
namespace Talmud.RedHeiferBoughtFromAGentile
open Catalog

def paragraph9 : List String := ["ודלמא", "דכולי", "עלמא", "לא", "חיישינן", "לרביעה", "והכא", "היינו", "טעמא", "דר\"א", "כדתני", "שילא", "דתני", "שילא", "מ\"ט", "דר'", "אליעזר", "(במדבר", "יט,", "ב)", "דבר", "אל", "בני", "ישראל", "ויקחו", "אליך", "בני", "ישראל", "יקחו", "ואין", "העובדי", "כוכבים", "יקחו"]
def paragraph10 : List String := ["לא", "סלקא", "דעתך", "דקתני", "סיפא", "וכן", "היה", "רבי", "אליעזר", "פוסל", "בכל", "הקרבנות", "כולן", "ואי", "סלקא", "דעתך", "כדתני", "שילא", "בשלמא", "פרה", "כתיב", "בה", "קיחה", "אלא", "כולהו", "קרבנות", "קיחה", "כתיב", "בהו", "ודלמא", "עד", "כאן", "לא", "פליגי", "רבנן", "עליה", "דרבי", "אליעזר"]

def words : List String := paragraph9 ++ paragraph10
abbrev disqualifiedBySheila (fromGentile takingWritten : Bool) := fromGentile && takingWritten
abbrev disqualifiedByEliezer (fromGentile takingWritten : Bool) := fromGentile || (fromGentile && takingWritten)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 39).take 4 = ["היה", "רבי", "אליעזר", "פוסל"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 26).take 7 = ["בני", "ישראל", "יקחו", "ואין", "העובדי", "כוכבים", "יקחו"]) ∧
    (disqualifiedBySheila true t = true ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 38).take 8 = ["וכן", "היה", "רבי", "אליעזר", "פוסל", "בכל", "הקרבנות", "כולן"]) ∧
    (disqualifiedByEliezer true false = true ∧ disqualifiedBySheila true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RedHeiferBoughtFromAGentile
