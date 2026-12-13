import VerifiedTalmud.Catalog
/-! 20a:9. With one contribution for each effect in Rabbi Shimon ben Elazar’s report, the count exceeds a single grouped action exactly when both layers are affected. If a model counts only intended effects, with extinguishing intended, losing the intent to kindle removes the second count. This explains the question without resolving it. -/
namespace Talmud.ShimonTwoLayersOfCoals
open Catalog

def words : List String := ["תנו", "רבנן", "החותה", "גחלים", "בשבת", "חייב", "חטאת", "רבי", "שמעון", "בן", "אלעזר", "אומר", "משום", "רבי", "אליעזר", "ברבי", "צדוק", "חייב", "שתים", "מפני", "שהוא", "מכבה", "את", "העליונות", "ומבעיר", "את", "התחתונות", "במאי", "עסקינן", "אי", "דקא", "מיכוין", "לכבות", "ולהבעיר", "מאי", "טעמא", "דמאן", "דפטר", "אלא", "דלא", "קא", "מכוין", "להבעיר", "מאי", "טעמא", "דמאן", "דמחייב", "תרתי"]

def effects (upper lower : Bool) := (if upper then 1 else 0 : Nat) + (if lower then 1 else 0 : Nat)
def grouped (upper lower : Bool) := if upper || lower then 1 else 0

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-elazar» then decide ((words.drop 7).take 4 = ["רבי", "שמעון", "בן", "אלעזר"]) else
  false

theorem textualCase (u l : Bool) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 2).take 5 = ["החותה", "גחלים", "בשבת", "חייב", "חטאת"] ∧
     (words.drop 7).take 20 = ["רבי", "שמעון", "בן", "אלעזר", "אומר", "משום", "רבי", "אליעזר", "ברבי", "צדוק", "חייב", "שתים", "מפני", "שהוא", "מכבה", "את", "העליונות", "ומבעיר", "את", "התחתונות"]) ∧
    (effects u l > grouped u l ↔ u = true ∧ l = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> cases l <;> decide

theorem consequence (kindle : Bool) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 29).take 5 = ["אי", "דקא", "מיכוין", "לכבות", "ולהבעיר"] ∧
     (words.drop 38).take 10 = ["אלא", "דלא", "קא", "מכוין", "להבעיר", "מאי", "טעמא", "דמאן", "דמחייב", "תרתי"]) ∧
    (effects true kindle = 1 ↔ kindle = false) := by
  refine ⟨by decide, ?_⟩
  cases kindle <;> decide

end Talmud.ShimonTwoLayersOfCoals
