import VerifiedTalmud.Catalog
/-! 56b:4. The flag says whether the watch is incoming. South. -/
namespace Talmud.IncomingDivideInTheNorth
open Catalog

def words : List String := ["הנכנסין", "חולקין", "בצפון:", "ת\"ר", "הנכנסין", "חולקין", "בצפון", "כדי", "שיראו", "שהן", "נכנסין", "והיוצאין", "חולקין", "בדרום", "כדי", "שיראו", "שהן", "יוצאין:"]

abbrev side2698 (incoming : Bool) : String := if incoming then "north" else "south"

theorem textualCase  :
    ((words.drop 4).take 7 = ["הנכנסין", "חולקין", "בצפון", "כדי", "שיראו", "שהן", "נכנסין"]) ∧
    (side2698 true = "north") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 7 = ["והיוצאין", "חולקין", "בדרום", "כדי", "שיראו", "שהן", "יוצאין:"]) ∧
    (side2698 false = "south") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.IncomingDivideInTheNorth
