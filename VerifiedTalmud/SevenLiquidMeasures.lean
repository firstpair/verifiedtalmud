import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 88a:13–14. Take two communal layings of hands and seven liquid measures. The second answer keeps the number seven while allowing fewer vessels with gradations. -/
namespace Talmud.SevenLiquidMeasures
open Catalog

def paragraph13 : List String := ["אמר", "מר", "ואת", "מי", "אביא", "תחתיו", "לא", "סגיא", "דלא", "מעייל", "כדאמר", "רבינא", "גמירי", "שתי", "סמיכות", "בציבור", "הכא", "נמי", "גמירי", "דשבע", "מדות", "של", "לח", "היו", "במקדש"]
def paragraph14 : List String := ["ר'", "אלעזר", "בר'", "צדוק", "אומר", "שנתות", "היו", "בהין", "ולית", "ליה", "שבע", "מדות", "לית", "ליה", "ואי", "בעית", "אימא", "מאי", "שבע", "מדות", "שבע", "מדידות:"]

def words : List String := paragraph13 ++ paragraph14



def participant (p : Person) : Bool :=
  if p = «ravina-unspecified» then decide ((paragraph13.drop 11).take 1 = ["רבינא"]) else
  if p = «elazar-ben-tzadok-unspecified» then decide ((paragraph14.drop 0).take 4 = ["ר'", "אלעזר", "בר'", "צדוק"]) else
  false

theorem textualCase (s m : Nat) :
    (participant «ravina-unspecified» = true ∧
     participant «elazar-ben-tzadok-unspecified» = true) ∧
    (((words.drop 12).take 4 = ["גמירי", "שתי", "סמיכות", "בציבור"]) ∧
    (s = 2 → m = 7 → m - s = 5 ∧ s < m)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (m v : Nat) :
    (participant «ravina-unspecified» = true ∧
     participant «elazar-ben-tzadok-unspecified» = true) ∧
    (((words.drop 42).take 5 = ["מאי", "שבע", "מדות", "שבע", "מדידות:"]) ∧
    (m = 7 → v ≤ m → v ≤ 7)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

end Talmud.SevenLiquidMeasures
