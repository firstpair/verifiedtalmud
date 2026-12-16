import VerifiedTalmud.Catalog
/-! 17a:18. Shmuel’s statement as initially read requires a permanent blemish. The separate question concerns the intended use. If only use as dog food is possible, redemption even with a blemish would presuppose the contested permission. This is the objection. -/
namespace Talmud.PermanentBlemishAndRedemptionChallenge
open Catalog

def words : List String := ["אמר", "שמואל", "המקדיש", "את", "הטריפה", "צריכה", "מום", "קבוע", "לפדות", "עליו", "ש\"מ", "פודין", "את", "הקדשים", "להאכילן", "לכלבים"]

abbrev permits122 (permanent dogOnly dogAllowed : Bool) := permanent && (!dogOnly || dogAllowed)

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 0).take 2 = ["אמר", "שמואל"]) else
  false

theorem textualCase (d a : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 5).take 5 = ["צריכה", "מום", "קבוע", "לפדות", "עליו"]) ∧
    (permits122 false d a = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases a <;> decide

theorem consequence (a : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 10).take 6 = ["ש\"מ", "פודין", "את", "הקדשים", "להאכילן", "לכלבים"]) ∧
    (permits122 true true a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.PermanentBlemishAndRedemptionChallenge
