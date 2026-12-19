import VerifiedTalmud.Catalog
/-! 3a:13–14. For a rectangular house model only the size condition on the listed duties. The long side cannot compensate for a short side under four cubits. The continuation compares Rabbi Yehuda HaNasi with the Rabbis. Assume other requirements met and model their disagreement only on the four-cubit test for a temporary dwelling. The permanent house cases cannot decide between the two. -/
namespace Talmud.PermanentDwellingAndFourCubits
open Catalog

def paragraph13 : List String := ["מאן", "תנא", "להא", "דתנו", "רבנן", "בית", "שאין", "בו", "ארבע", "אמות", "על", "ארבע", "אמות", "פטור", "מן", "המזוזה", "ומן", "המעקה", "ואינו", "מטמא", "בנגעים", "ואינו", "נחלט", "בבתי", "ערי", "חומה"]
def paragraph14 : List String := ["ואין", "חוזרין", "עליו", "מעורכי", "המלחמה", "ואין", "מערבין", "בו", "ואין", "משתתפין", "בו", "ואין", "מניחין", "בו", "עירוב"]

def words : List String := paragraph13 ++ paragraph14
def context3bp2 : List String := ["לימא", "רבי", "היא", "ולא", "רבנן", "אפילו", "תימא", "רבנן", "עד", "כאן", "לא", "קאמרי", "רבנן", "התם", "אלא", "לענין", "סוכה", "דדירת", "עראי", "היא", "אבל", "לגבי", "בית", "דדירת", "קבע", "הוא", "אפי'", "רבנן", "מודו", "דאי", "אית", "ביה", "ד'", "אמות", "על", "ד'", "אמות", "דיירי", "ביה", "אינשי", "ואי", "לא", "לא", "דיירי", "ביה", "אינשי:"]
def context3bp1 : List String := ["ואין", "עושין", "אותו", "עיבור", "בין", "שתי", "עיירות", "ואין", "האחין", "והשותפין", "חולקין", "בו"]
def adequate (x y : Nat) := 4 ≤ x ∧ 4 ≤ y
def residentialGate (permanent strict : Bool) (x y : Nat) :=
  (permanent = false ∧ strict = false) ∨ adequate x y
def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((context3bp2.drop 0).take 5 = ["לימא", "רבי", "היא", "ולא", "רבנן"]) else
  false

theorem textualCase (x y : Nat) :
    ((words.drop 5).take 8 = ["בית", "שאין", "בו", "ארבע", "אמות", "על", "ארבע", "אמות"] ∧
     (words.drop 13).take 5 = ["פטור", "מן", "המזוזה", "ומן", "המעקה"]) ∧
    (¬ adequate 2 8 ∧ 2*8 = 4*4 ∧ (adequate x y ↔ 4 ≤ min x y)) := by
  refine ⟨by decide, ?_⟩
  unfold adequate
  omega

theorem consequence (x y : Nat) :
    (inPassage «rabi» = true ∧
     (words.drop 26).take 5 = ["ואין", "חוזרין", "עליו", "מעורכי", "המלחמה"] ∧
     (words.drop 37).take 4 = ["ואין", "מניחין", "בו", "עירוב"]) ∧
    (((context3bp2.drop 20).take 9 = ["אבל", "לגבי", "בית", "דדירת", "קבע", "הוא", "אפי'", "רבנן", "מודו"] ∧ (context3bp1.drop 0).take 12 = ["ואין", "עושין", "אותו", "עיבור", "בין", "שתי", "עיירות", "ואין", "האחין", "והשותפין", "חולקין", "בו"]) ∧ ((residentialGate true true x y ↔ residentialGate true false x y) ∧ (¬ adequate x y → residentialGate false false x y ∧ ¬ residentialGate false true x y))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  simp [residentialGate]

end Talmud.PermanentDwellingAndFourCubits
