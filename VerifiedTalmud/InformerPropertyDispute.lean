import VerifiedTalmud.Catalog
/-! 119a:6–7. A true flag means that sage permits destroying an informer’s property. The paragraph does not say who held which view. Rank protection by number. The reasoning says his property is not protected more than his person. -/
namespace Talmud.InformerPropertyDispute
open Catalog

def paragraph6 : List String := ["ממון", "מסור", "רב", "הונא", "ורב", "יהודה", "חד", "אמר", "מותר", "לאבדו", "ביד", "וח\"א", "אסור", "לאבדו", "ביד"]
def paragraph7 : List String := ["מ\"ד", "מותר", "לאבדו", "ביד", "לא", "יהא", "ממונו", "חמור", "מגופו", "ומ\"ד", "אסור", "לאבדו", "דלמא", "הוה", "ליה", "זרעא", "מעליא", "וכתיב", "(איוב", "כז,", "יז)", "יכין", "רשע", "וצדיק", "ילבש:"]

def words : List String := paragraph6 ++ paragraph7
abbrev fits (a b : Bool) := a != b

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 3).take 1 = ["הונא"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 5).take 1 = ["יהודה"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 6).take 5 = ["חד", "אמר", "מותר", "לאבדו", "ביד"]) ∧
    (fits a b = true ↔ (a = true ∧ b = false) ∨ (a = false ∧ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (m g : Nat) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 19).take 5 = ["לא", "יהא", "ממונו", "חמור", "מגופו"]) ∧
    (m ≤ g → g = 0 → m = 0) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.InformerPropertyDispute
