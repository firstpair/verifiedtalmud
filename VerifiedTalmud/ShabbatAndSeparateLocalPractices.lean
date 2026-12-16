import VerifiedTalmud.Catalog
/-! 14a:10–11. Model the geographic premise of this objection. Divergent practice in separate places fails that premise when locales remain distinct. Treating all places as one would change the result exactly for different localities with divergent practices. The passage rejects this merger. -/
namespace Talmud.ShabbatAndSeparateLocalPractices
open Catalog

def paragraph10 : List String := ["והאי", "מאי", "תיובתא", "מקומות", "מקומות", "שאני", "ודקארי", "לה", "מאי", "קארי", "לה"]
def paragraph11 : List String := ["ס\"ד", "אמינא", "משום", "חומרא", "דשבת", "כמקום", "אחד", "דמי", "קמ\"ל"]

def words : List String := paragraph10 ++ paragraph11
abbrev conflict158 (same differs merge : Bool) := (same || merge) && differs

theorem textualCase (d : Bool) :
    ((words.drop 3).take 3 = ["מקומות", "מקומות", "שאני"]) ∧
    (conflict158 false d false = false ∧ conflict158 true d false = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (s d : Bool) :
    ((words.drop 13).take 7 = ["משום", "חומרא", "דשבת", "כמקום", "אחד", "דמי", "קמ\"ל"]) ∧
    (conflict158 s d true ≠ conflict158 s d false ↔ s = false ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases d <;> decide

end Talmud.ShabbatAndSeparateLocalPractices
