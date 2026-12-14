import VerifiedTalmud.Catalog
/-! 68b:17. Use Rava’s two possibilities. Strict includes impaired flavor in the ban. Improves means the particular mixture benefits. Only those two flavor classes are considered. Given prohibition despite impaired taste, only the strict position explains the result in this model. -/
namespace Talmud.RavaTasteAlternatives
open Catalog

def words : List String := ["אמר", "רבא", "הלכתא", "נותן", "טעם", "לפגם", "מותר", "ועכברא", "בשיכרא", "לא", "ידענא", "מאי", "טעמא", "דרב", "אי", "משום", "דקסבר", "נותן", "טעם", "לפגם", "אסור", "ולית", "הלכתא", "כוותיה", "אי", "משום", "דקסבר", "נותן", "טעם", "לפגם", "מותר", "ועכברא", "בשיכרא", "אשבוחי", "משבח"]

abbrev forbid (strict improves : Bool) := strict || improves

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  if p = «rav» then decide ((words.drop 13).take 1 = ["דרב"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav» = true ∧
     (words.drop 9).take 5 = ["לא", "ידענא", "מאי", "טעמא", "דרב"] ∧
     (words.drop 14).take 7 = ["אי", "משום", "דקסבר", "נותן", "טעם", "לפגם", "אסור"]) ∧
    ((forbid true a = true ∧ forbid false b = true) ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (strict improves : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav» = true ∧
     (words.drop 2).take 5 = ["הלכתא", "נותן", "טעם", "לפגם", "מותר"] ∧
     (words.drop 31).take 4 = ["ועכברא", "בשיכרא", "אשבוחי", "משבח"]) ∧
    ((forbid strict improves = true ∧ improves = false) ↔ strict = true ∧ improves = false) := by
  refine ⟨by decide, ?_⟩
  cases strict <;> cases improves <;> decide

end Talmud.RavaTasteAlternatives
