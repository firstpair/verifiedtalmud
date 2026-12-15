import VerifiedTalmud.Catalog
/-! 155b:7. Both suggestions are answered by appeal to the actual incident. The repeated wording does not itself decide either hypothetical. Compare the material between the opening verb and the common four-word response. -/
namespace Talmud.TheTwiceRepeatedIncidentReply
open Catalog

def words : List String := ["ולישלח", "ליה", "תינוק", "מעשה", "שהיה", "כך", "היה", "ולישלח", "ליה", "תינוקת", "בת", "שתים", "עשרה", "שנה", "ויום", "אחד", "מעשה", "שהיה", "כך", "היה"]

abbrev questions75 := words.splitOn "ולישלח"
abbrev ending75 (n : Nat) := (questions75[n]!.reverse.take 4).reverse

theorem textualCase  :
    ((words.drop 0).take 7 = ["ולישלח", "ליה", "תינוק", "מעשה", "שהיה", "כך", "היה"] ∧
     (words.drop 7).take 13 = ["ולישלח", "ליה", "תינוקת", "בת", "שתים", "עשרה", "שנה", "ויום", "אחד", "מעשה", "שהיה", "כך", "היה"]) ∧
    (ending75 1 = ["מעשה","שהיה","כך","היה"] ∧ ending75 2 = ending75 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 7 = ["תינוקת", "בת", "שתים", "עשרה", "שנה", "ויום", "אחד"]) ∧
    (questions75[1]!.take 2 = ["ליה","תינוק"] ∧ questions75[1]!.length = 6 ∧ questions75[2]!.take 8 = ["ליה","תינוקת","בת","שתים","עשרה","שנה","ויום","אחד"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheTwiceRepeatedIncidentReply
