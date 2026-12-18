import VerifiedTalmud.Catalog
/-! 76a:4. Rabbi Shimon ben Yohai is asked about annual provision at 76a:2. These alternative answers distinguish freshness from baggage. Count one ration per day with no spoilage or surplus. For the travel answer to the students’ question, suppose all remaining rations must be taken along. With daily provision at the new site the reserve after eating is zero. -/
namespace Talmud.MannaFreshnessAndTravel
open Catalog

def words : List String := ["דבר", "אחר", "שהיו", "אוכלין", "אותו", "כשהוא", "חם", "דבר", "אחר", "מפני", "משאוי", "הדרך"]

def context76ap2 : List String := ["שאלו", "תלמידיו", "את", "רבי", "שמעון", "בן", "יוחי", "מפני", "מה", "לא", "ירד", "להם", "לישראל", "מן", "פעם", "אחת", "בשנה", "אמר", "להם", "אמשול", "לכם", "משל", "למה", "הדבר", "דומה", "למלך", "בשר", "ודם", "שיש", "לו", "בן", "אחד", "פסק", "לו", "מזונותיו", "פעם", "אחת", "בשנה", "ולא", "היה", "מקביל", "פני", "אביו", "אלא", "פעם", "אחת", "בשנה", "עמד", "ופסק", "מזונותיו", "בכל", "יום", "והיה", "מקביל", "פני", "אביו", "כל", "יום"]
abbrev carry1765 (issued daysEaten : Nat) := issued - daysEaten
def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((context76ap2.drop 3).take 4 = ["רבי", "שמעון", "בן", "יוחי"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 7 = ["דבר", "אחר", "שהיו", "אוכלין", "אותו", "כשהוא", "חם"] ∧
     (words.drop 7).take 5 = ["דבר", "אחר", "מפני", "משאוי", "הדרך"]) ∧
    (carry1765 (n+1) 1 = n ∧ carry1765 1 1 = 0) := by
  refine ⟨by decide, ?_⟩
  unfold carry1765
  omega

theorem consequence (supply elapsed : Nat) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 9).take 3 = ["מפני", "משאוי", "הדרך"]) ∧
    (0 < carry1765 supply elapsed ↔ elapsed < supply) := by
  refine ⟨by decide, ?_⟩
  unfold carry1765
  omega

end Talmud.MannaFreshnessAndTravel
