import VerifiedTalmud.Catalog
/-! 58a:17. Take five animals in each group, as the teaching states. Ten are needed for the tithe. According to ben Azzai those born in Elul are tithed by themselves. Five animals fall short of ten. -/
namespace Talmud.ElulLambsApart
open Catalog

def words : List String := ["תניא", "באיזה", "צד", "אמר", "בן", "עזאי", "האלולים", "מתעשרין", "לעצמן", "נולדו", "לו", "ה'", "באב", "וה'", "באלול", "אין", "מצטרפין", "ה'", "באלול", "וה'", "בתשרי", "אין", "מצטרפין", "ה'", "בתשרי", "וה'", "באב", "מצטרפין"]

def inPassage (p : Person) : Bool :=
  if p = «shimon-b-azzai» then decide ((words.drop 5).take 1 = ["עזאי"]) else
  false

theorem textualCase (a t : Nat) :
    (inPassage «shimon-b-azzai» = true ∧
     (words.drop 23).take 5 = ["ה'", "בתשרי", "וה'", "באב", "מצטרפין"]) ∧
    (a = 5 → t = 5 → a + t = 10) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (e : Nat) :
    (inPassage «shimon-b-azzai» = true ∧
     (words.drop 6).take 3 = ["האלולים", "מתעשרין", "לעצמן"]) ∧
    (e = 5 → e < 10 ∧ 10 - e = 5) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ElulLambsApart
