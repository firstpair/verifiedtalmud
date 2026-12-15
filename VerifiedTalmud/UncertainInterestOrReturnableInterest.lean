import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 27b:9–11. The first flag says the arrangement is only possibly interest, the second that the ruling follows Rabbi Yehuda. Rabbi Yehuda permits possible interest, as with Boethus ben Zunen, whose buyer ate the produce on Rabbi Elazar ben Azarya’s word; the Rabbis forbid it. The first flag says the interest is given on condition that it be returned, the second that the ruling follows Rabbi Yehuda. Rava says all forbid possible interest; the dispute is over returnable interest, which Rabbi Yehuda permits. -/
namespace Talmud.UncertainInterestOrReturnableInterest
open Catalog

def paragraph9 : List String := ["ר'", "יהודה", "אומר", "אפילו", "לוקח", "אוכל", "פירות", "מותר", "וא\"ר", "יהודה", "מעשה", "בביתוס", "בן", "זונן", "שעשה", "שדהו", "מכר", "על", "פי", "ראב\"ע", "ולוקח", "אוכל", "פירות", "היה", "אמרו", "לו", "משם", "ראיה", "מוכר", "אוכל", "פירות", "היה", "ולא", "לוקח"]
def paragraph10 : List String := ["מאי", "בינייהו", "צד", "אחד", "ברבית", "איכא", "בינייהו", "מר", "סבר", "צד", "אחד", "ברבית", "מותר", "ומר", "סבר", "צד", "אחד", "ברבית", "אסור"]
def paragraph11 : List String := ["רבא", "אמר", "דכ\"ע", "צד", "אחד", "ברבית", "אסור", "והכא", "רבית", "ע\"מ", "להחזיר", "איכא", "בינייהו", "מר", "סבר", "רבית", "ע\"מ", "להחזיר", "מותר", "ומר", "סבר", "אסור:"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev permittedTzadEchad (uncertainInterest yehudaView : Bool) : Bool := !uncertainInterest || yehudaView
abbrev permittedReturnable (returnable yehudaView : Bool) : Bool := returnable && yehudaView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 0).take 2 = ["ר'", "יהודה"]) else
  if p = «boethus-b-zunen» then decide ((words.drop 11).take 3 = ["בביתוס", "בן", "זונן"]) else
  if p = «rava» then decide ((words.drop 53).take 1 = ["רבא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «boethus-b-zunen» = true ∧
     inPassage «rava» = true ∧
     (words.drop 41).take 12 = ["מר", "סבר", "צד", "אחד", "ברבית", "מותר", "ומר", "סבר", "צד", "אחד", "ברבית", "אסור"]) ∧
    (permittedTzadEchad true true = true ∧ permittedTzadEchad true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «boethus-b-zunen» = true ∧
     inPassage «rava» = true ∧
     (words.drop 53).take 7 = ["רבא", "אמר", "דכ\"ע", "צד", "אחד", "ברבית", "אסור"]) ∧
    (permittedReturnable a b = true ↔ (a = true ∧ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.UncertainInterestOrReturnableInterest
