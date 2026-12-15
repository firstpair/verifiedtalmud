import VerifiedTalmud.Catalog
/-! 44b:14. The first flag marks a sale to her relatives, the second the view said in the name of Rabbi Elazar. The first view forbids the sale to relatives, since the buyer must be able to marry her. Rav Hamnuna (two catalog entries) and the Rabbi Elazar of this baraita are left unnamed. The flags are as above. In his name they said he may sell her even to relatives; a sale to others is allowed on both views. -/
namespace Talmud.SellingHerToRelatives
open Catalog

def words : List String := ["מתיב", "רב", "המנונא", "אין", "מוכרה", "לקרובים", "משום", "ר'", "אלעזר", "אמרו", "מוכרה", "לקרובים"]

abbrev maySell (toRelative followsElazar : Bool) : Bool := !toRelative || followsElazar

theorem textualCase (e : Bool) :
    ((words.drop 3).take 3 = ["אין", "מוכרה", "לקרובים"]) ∧
    (maySell true e = e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (e : Bool) :
    ((words.drop 6).take 6 = ["משום", "ר'", "אלעזר", "אמרו", "מוכרה", "לקרובים"]) ∧
    (maySell false e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.SellingHerToRelatives
