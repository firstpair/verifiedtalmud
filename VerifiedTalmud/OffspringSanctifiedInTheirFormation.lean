import VerifiedTalmud.Catalog
/-! 114a:4–6. A harlot’s payment, the price of a dog, diverse kinds and one born by caesarean section, four cases, alongside the four of offerings of lesser sanctity; n is the total listed. He holds that offspring of consecrated animals are sanctified in their formation, so the case is possible. -/
namespace Talmud.OffspringSanctifiedInTheirFormation
open Catalog

def paragraph4 : List String := ["הלכך", "רובע", "ונרבע", "דבר", "ערוה", "מוקצה", "ונעבד", "עבודת", "כוכבים", "בקדשים", "קלים"]
def paragraph5 : List String := ["אתנן", "ומחיר", "כלאים", "יוצא", "דופן", "בולדות", "קדשים"]
def paragraph6 : List String := ["קסבר", "ולדי", "קדשים", "בהוייתן", "הן", "קדושים:"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev lightCases : Nat := 4
abbrev offspringCases : Nat := 4
abbrev holyInFormation (offspring : Bool) : Bool := offspring

theorem textualCase (n : Nat) :
    ((words.drop 11).take 5 = ["אתנן", "ומחיר", "כלאים", "יוצא", "דופן"]) ∧
    (n = lightCases + offspringCases → n = 8) := by
  refine ⟨by decide, ?_⟩
  unfold lightCases offspringCases
  omega

theorem consequence  :
    ((words.drop 18).take 5 = ["קסבר", "ולדי", "קדשים", "בהוייתן", "הן"]) ∧
    (holyInFormation true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OffspringSanctifiedInTheirFormation
