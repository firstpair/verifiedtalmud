import VerifiedTalmud.Catalog
/-! 51a:2–3. The teaching adds his own height to the two. The verse on loving one’s fellow is read as choosing a quick death for him. -/
namespace Talmud.StoningPlaceThreeHeights
open Catalog

def paragraph2 : List String := ["איתיביה", "בית", "הסקילה", "היה", "גבוה", "שתי", "קומות", "ותני", "עלה", "וקומה", "שלו", "הרי", "כאן", "שלש", "ואי", "סלקא", "דעתך", "יש", "חבטה", "בפחות", "מי'", "למה", "לי", "כולי", "האי"]
def paragraph3 : List String := ["ולטעמיך", "נעביד", "עשרה", "אלא", "כר\"נ", "דאמר", "ר\"נ", "אמר", "רבה", "בר", "אבוה", "אמר", "קרא", "(ויקרא", "יט,", "יח)", "ואהבת", "לרעך", "כמוך", "ברור", "לו", "מיתה", "יפה"]

def words : List String := paragraph2 ++ paragraph3
abbrev extraHeight (minimumSuffices preferQuickDeath : Bool) := !minimumSuffices || preferQuickDeath

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-avuha» then decide ((words.drop 33).take 3 = ["רבה", "בר", "אבוה"]) else
  false

theorem textualCase (h : Nat) :
    (inPassage «rabbah-b-avuha» = true ∧
     (words.drop 1).take 6 = ["בית", "הסקילה", "היה", "גבוה", "שתי", "קומות"]) ∧
    (h = 2 → h + 1 = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (q : Bool) :
    (inPassage «rabbah-b-avuha» = true ∧
     (words.drop 44).take 4 = ["ברור", "לו", "מיתה", "יפה"]) ∧
    (extraHeight true q = true ↔ q = true) := by
  refine ⟨by decide, ?_⟩
  cases q <;> decide

end Talmud.StoningPlaceThreeHeights
