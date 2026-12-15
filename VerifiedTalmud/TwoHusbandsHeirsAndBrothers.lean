import VerifiedTalmud.Catalog
/-! 80a:1–2. In the two-marriage case a Levite’s daughter loses access to the tithe and a priest’s daughter to teruma. The flag selects between those two families of origin. For either husband the heirs do not inherit her marriage contract. If the husbands die, each brother performs ḥalitza and does not enter levirate marriage. The triple follows that order. -/
namespace Talmud.TwoHusbandsHeirsAndBrothers
open Catalog

def paragraph1 : List String := ["בת", "לוי", "מן", "המעשר", "בת", "כהן", "מן", "התרומה"]
def paragraph2 : List String := ["ואין", "יורשין", "של", "זה", "ויורשין", "של", "זה", "יורשים", "כתובתה", "ואם", "מתו", "אחיו", "של", "זה", "ואחיו", "של", "זה", "חולצין", "ולא", "מייבמין"]

def words : List String := paragraph1 ++ paragraph2
abbrev barredFood (priestDaughter : Bool) := if priestDaughter then "teruma" else "tithe"
abbrev outcomes (_secondFamily : Bool) : Bool × Bool × Bool := (false,true,false)

theorem textualCase  :
    ((words.drop 0).take 8 = ["בת", "לוי", "מן", "המעשר", "בת", "כהן", "מן", "התרומה"]) ∧
    (barredFood false = "tithe" ∧ barredFood true = "teruma") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f : Bool) :
    ((words.drop 8).take 9 = ["ואין", "יורשין", "של", "זה", "ויורשין", "של", "זה", "יורשים", "כתובתה"] ∧
     (words.drop 25).take 3 = ["חולצין", "ולא", "מייבמין"]) ∧
    (outcomes f = (false,true,false)) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.TwoHusbandsHeirsAndBrothers
