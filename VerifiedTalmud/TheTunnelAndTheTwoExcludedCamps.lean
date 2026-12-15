import VerifiedTalmud.Catalog
/-! 27b:9–10. Assume the two sanctities are absent underground on Yohanan’s reading. Compare a route still within the Levite camp. The two flags denote membership in the camps of the Divine Presence and the Levites. Test only these two restrictions. -/
namespace Talmud.TheTunnelAndTheTwoExcludedCamps
open Catalog

def paragraph9 : List String := ["אירע", "קרי", "באחד", "מהן", "[וכו']:"]
def paragraph10 : List String := ["מסייע", "ליה", "לר'", "יוחנן", "דאמר", "מחילות", "לא", "נתקדשו", "ובעל", "קרי", "משתלח", "חוץ", "לשני", "מחנות:"]

def words : List String := paragraph9 ++ paragraph10
abbrev accessible (presence levites : Bool) := !(presence || levites)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 7).take 2 = ["לר'", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 5).take 8 = ["מסייע", "ליה", "לר'", "יוחנן", "דאמר", "מחילות", "לא", "נתקדשו"]) ∧
    (accessible false false = true ∧ accessible false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p l : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 13).take 6 = ["ובעל", "קרי", "משתלח", "חוץ", "לשני", "מחנות:"]) ∧
    (accessible p l = true ↔ p = false ∧ l = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases l <;> decide

end Talmud.TheTunnelAndTheTwoExcludedCamps
