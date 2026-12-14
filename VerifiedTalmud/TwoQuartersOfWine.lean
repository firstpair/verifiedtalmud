import VerifiedTalmud.Catalog
/-! 29a:15–17. A log has four quarters, so two quarters are half a log. The baraita speaks of cooked wine, of which a little suffices. Rav Giddel reports Rav’s measure for vinegar. -/
namespace Talmud.TwoQuartersOfWine
open Catalog

def paragraph15 : List String := ["גופא", "אמר", "רב", "מערבין", "בשתי", "רביעיות", "של", "יין", "ומי", "בעינן", "כולי", "האי", "והתניא", "רבי", "שמעון", "בן", "אלעזר", "אומר", "יין", "כדי", "לאכול", "בו", "חומץ", "כדי", "לטבל", "בו", "זיתים", "ובצלים", "כדי", "לאכול", "בהן", "שתי", "סעודות"]
def paragraph16 : List String := ["התם", "בחמרא", "מבשלא"]
def paragraph17 : List String := ["אמר", "מר", "חומץ", "כדי", "לטבל", "בו", "אמר", "רב", "גידל", "אמר", "רב", "כדי", "לטבל", "בו", "מזון", "שתי", "סעודות", "של", "ירק", "איכא", "דאמרי", "אמר", "רב", "גידל", "אמר", "רב", "ירק", "הנאכל", "בשתי", "סעודות"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17
abbrev needsTwoQuarters (wine cooked : Bool) := wine && !cooked

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 1).take 3 = ["אמר", "רב", "מערבין"]) else
  if p = «rabbi-shimon-b-elazar» then decide ((words.drop 14).take 3 = ["שמעון", "בן", "אלעזר"]) else
  if p = «rav-giddel» then decide ((words.drop 43).take 2 = ["רב", "גידל"]) else
  false

theorem textualCase (log quarters : Nat) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-shimon-b-elazar» = true ∧
     inPassage «rav-giddel» = true ∧
     (words.drop 3).take 5 = ["מערבין", "בשתי", "רביעיות", "של", "יין"]) ∧
    (log = 4 → quarters = 2 → 2 * quarters = log) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (c : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-shimon-b-elazar» = true ∧
     inPassage «rav-giddel» = true ∧
     (words.drop 33).take 3 = ["התם", "בחמרא", "מבשלא"]) ∧
    (needsTwoQuarters true c = true ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.TwoQuartersOfWine
