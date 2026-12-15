import VerifiedTalmud.Catalog
/-! 9b:13–14. The flags mark that it was slaughtered for an owner obliged to bring a sin offering like Nahshon’s, and that Nahshon’s sin offering counts as a burnt offering. Rav reports this in the name of Mavog: then no other sin-offering owner is meant, and the offering is fit. The flags mark that it was slaughtered for the sake of the type of Nahshon’s sin offering and that that offering counts as a burnt offering. In the version “there is one who says”, Rav reports in Mavog’s name that this is a change of offering type, so it is unfit. -/
namespace Talmud.MavogOnNahshonsSinOffering
open Catalog

def paragraph13 : List String := ["אלא", "אי", "איתמר", "הכי", "איתמר", "אמר", "רב", "משמיה", "דמבוג", "חטאת", "ששחטה", "על", "שמחוייב", "חטאת", "כנחשון", "כשירה", "חטאת", "נחשון", "עולה", "היא"]
def paragraph14 : List String := ["איכא", "דאמר", "אמר", "רב", "משמיה", "דמבוג", "חטאת", "ששחטה", "לשם", "חטאת", "נחשון", "פסולה", "חטאת", "נחשון", "עולה", "היא"]

def words : List String := paragraph13 ++ paragraph14
abbrev fitForNahshonLike (forOwnerLikeNahshon nahshonIsBurnt : Bool) : Bool := forOwnerLikeNahshon && nahshonIsBurnt
abbrev unfitForNahshonType (forNahshonType nahshonIsBurnt : Bool) : Bool := forNahshonType && nahshonIsBurnt

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 5).take 2 = ["אמר", "רב"]) else
  false

theorem textualCase (o b : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 9).take 7 = ["חטאת", "ששחטה", "על", "שמחוייב", "חטאת", "כנחשון", "כשירה"]) ∧
    (fitForNahshonLike o b = true ↔ o = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases b <;> decide

theorem consequence (t b : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 26).take 6 = ["חטאת", "ששחטה", "לשם", "חטאת", "נחשון", "פסולה"]) ∧
    (unfitForNahshonType t b = true ↔ t = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases b <;> decide

end Talmud.MavogOnNahshonsSinOffering
