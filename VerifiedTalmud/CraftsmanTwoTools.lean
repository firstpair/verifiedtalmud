import VerifiedTalmud.Catalog
/-! 23b:13. Add the two adzes and two saws. With two tools of each of m kinds, two kinds give four. Rabbi Eliezer’s additions for the farmer and the donkey driver are not counted. -/
namespace Talmud.CraftsmanTwoTools
open Catalog

def words : List String := ["אם", "היה", "אומן", "נותן", "לו", "שני", "כלי", "אומנות", "מכל", "מין", "ומין", "חרש", "נותנין", "לו", "שני", "מצעדין", "ושני", "מגירות", "רבי", "אליעזר", "אומר", "אם", "היה", "איכר", "נותן", "לו", "צמדו", "חמר", "נותן", "לו", "חמורו"]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 19).take 1 = ["אליעזר"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 14).take 4 = ["שני", "מצעדין", "ושני", "מגירות"]) ∧
    (a = 2 → b = 2 → a + b = 4) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (t m : Nat) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 3).take 8 = ["נותן", "לו", "שני", "כלי", "אומנות", "מכל", "מין", "ומין"]) ∧
    (t = 2*m → m = 2 → t = 4) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.CraftsmanTwoTools
