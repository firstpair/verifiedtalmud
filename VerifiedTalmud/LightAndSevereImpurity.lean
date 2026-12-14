import VerifiedTalmud.Catalog
/-! 44a:1–2. Rank penalties by number. The derived case d may not exceed its source s. Rank a prohibition as one and death as two, and attach them to the light and severe impurities. -/
namespace Talmud.LightAndSevereImpurity
open Catalog

def paragraph1 : List String := ["אם", "לא", "נאמרו", "חמורות", "הייתי", "אומר", "על", "החמורות", "במיתה", "הא", "מטומאת", "שרץ", "קאתיא", "ודיו", "לבא", "מן", "הדין", "להיות", "כנדון"]
def paragraph2 : List String := ["אמר", "זעירי", "קלות", "טומאת", "שרץ", "חמורות", "טומאת", "מת", "והכי", "קאמר", "אילו", "נאמר", "טומאת", "שרץ", "ונאמר", "מעשר", "ותרומה", "ולא", "נאמרה", "טומאת", "מת", "הייתי", "אומר", "[קלות]", "על", "הקלות", "בלאו", "ועל", "החמורות", "במיתה"]

def words : List String := paragraph1 ++ paragraph2


def inPassage (p : Person) : Bool :=
  if p = «zeiri» then decide ((words.drop 20).take 1 = ["זעירי"]) else
  false

theorem textualCase (d s : Nat) :
    (inPassage «zeiri» = true ∧
     (words.drop 13).take 6 = ["ודיו", "לבא", "מן", "הדין", "להיות", "כנדון"]) ∧
    (d ≤ s → s = 1 → d ≤ 1) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (l h : Nat) :
    (inPassage «zeiri» = true ∧
     (words.drop 21).take 6 = ["קלות", "טומאת", "שרץ", "חמורות", "טומאת", "מת"] ∧
     (words.drop 43).take 6 = ["על", "הקלות", "בלאו", "ועל", "החמורות", "במיתה"]) ∧
    (l = 1 → h = 2 → l < h ∧ h - l = 1) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.LightAndSevereImpurity
