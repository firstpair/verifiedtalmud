import VerifiedTalmud.Catalog
/-! 83a:3–5. The first flag selects Rabbi Shimon’s view, the second records sprinkling inside. Rabbi Eliezer disqualifies before any atonement. Only once the priest has atoned inside. -/
namespace Talmud.BloodBroughtInsideToAtone
open Catalog

def paragraph3 : List String := ["נכנס", "לכפר:", "תניא", "רבי", "אליעזר", "אומר", "נאמר", "כאן", "לכפר", "בקודש", "ונאמר", "להלן", "(ויקרא", "טז,", "יז)", "וכל", "אדם", "לא", "יהיה", "באהל", "מועד", "בבואו", "לכפר", "בקדש"]
def paragraph4 : List String := ["מה", "להלן", "בשלא", "כיפר", "אף", "כאן", "בשלא", "כיפר"]
def paragraph5 : List String := ["רבי", "שמעון", "אומר", "נאמר", "כאן", "לכפר", "ונאמר", "להלן", "(ויקרא", "טז,", "כז)", "ואת", "פר", "החטאת", "ואת", "שעיר", "החטאת", "אשר", "הובא", "את", "דמם", "לכפר", "מה", "להלן", "בשכיפר", "אף", "כאן", "בשכיפר"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev disqualified (shimonView sprinkled : Bool) := !shimonView || sprinkled

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 2).take 4 = ["תניא", "רבי", "אליעזר", "אומר"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 32).take 4 = ["רבי", "שמעון", "אומר", "נאמר"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 24).take 8 = ["מה", "להלן", "בשלא", "כיפר", "אף", "כאן", "בשלא", "כיפר"]) ∧
    (disqualified false s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 54).take 6 = ["מה", "להלן", "בשכיפר", "אף", "כאן", "בשכיפר"]) ∧
    (disqualified true s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.BloodBroughtInsideToAtone
