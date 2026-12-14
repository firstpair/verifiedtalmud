import VerifiedTalmud.Catalog
/-! 71b:7–8. The first flag marks money put down and released. Rav Huna bar Manoaḥ, who reports it, has no catalog entry. The second flag marks the gentile taking the money and handing it over himself. -/
namespace Talmud.GentileLenderThroughAJew
open Catalog

def paragraph7 : List String := ["אמר", "רב", "הונא", "בר", "מנוח", "משמיה", "דרב", "אחא", "בריה", "דרב", "איקא", "הכא", "במאי", "עסקינן", "כגון", "דאמר", "ליה", "הניחם", "על", "גבי", "קרקע", "והיפטר", "אי", "הכי", "מאי", "למימרא"]
def paragraph8 : List String := ["אלא", "אמר", "רב", "פפא", "כגון", "שנטל", "ונתן", "ביד", "ואכתי", "מאי", "למימרא", "מהו", "דתימא", "נכרי", "גופיה", "כי", "עביד", "אדעתא", "דישראל", "קא", "גמיר", "ויהיב", "קמ\"ל"]

def words : List String := paragraph7 ++ paragraph8
abbrev gentileLends (leftOnGround handedByGentile : Bool) := leftOnGround || handedByGentile

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-rav-iqa» then decide ((words.drop 6).take 5 = ["דרב", "אחא", "בריה", "דרב", "איקא"]) else
  if p = «rav-pappa» then decide ((words.drop 26).take 4 = ["אלא", "אמר", "רב", "פפא"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rav-aha-b-rav-iqa» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 17).take 5 = ["הניחם", "על", "גבי", "קרקע", "והיפטר"]) ∧
    (gentileLends true h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (h : Bool) :
    (inPassage «rav-aha-b-rav-iqa» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 30).take 4 = ["כגון", "שנטל", "ונתן", "ביד"]) ∧
    (gentileLends false h = true ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.GentileLenderThroughAJew
