import VerifiedTalmud.Catalog
/-! 8b:6–7. Three collect and three distribute. Whether the same people may serve is left open. The first flag marks the communal fund rather than the plate, and the second a poor person of the town. -/
namespace Talmud.CharityPlateAndFund
open Catalog

def paragraph6 : List String := ["תמחוי", "נגבית", "בשלשה", "ומתחלקת", "בשלשה", "שגבויה", "וחלוקה", "שוים", "תמחוי", "בכל", "יום", "קופה", "מערב", "שבת", "לערב", "שבת"]
def paragraph7 : List String := ["תמחוי", "לעניי", "עולם", "קופה", "לעניי", "העיר", "ורשאים", "בני", "העיר", "לעשות", "קופה", "תמחוי", "ותמחוי", "קופה", "ולשנותה", "לכל", "מה", "שירצו"]

def words : List String := paragraph6 ++ paragraph7
abbrev eligible (fund localPoor : Bool) := !fund || localPoor

theorem textualCase (c d : Nat) :
    ((words.drop 0).take 5 = ["תמחוי", "נגבית", "בשלשה", "ומתחלקת", "בשלשה"]) ∧
    (c = 3 → d = 3 → c + d = 6) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (f l : Bool) :
    ((words.drop 16).take 6 = ["תמחוי", "לעניי", "עולם", "קופה", "לעניי", "העיר"]) ∧
    (eligible f l = false ↔ f = true ∧ l = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases l <;> decide

end Talmud.CharityPlateAndFund
