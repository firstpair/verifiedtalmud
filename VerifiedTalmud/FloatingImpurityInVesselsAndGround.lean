import VerifiedTalmud.Catalog
/-! 63b:13. A doubtful floating impurity is pure both in vessels and on the ground, according to the first Tanna. The first flag marks Rabbi Shimon’s view; the second that the impurity is in a vessel. ר"ש of the baraita is taken to be Rabbi Shimon bar Yoḥai. Rabbi Shimon holds that in vessels it is impure and on the ground pure. -/
namespace Talmud.FloatingImpurityInVesselsAndGround
open Catalog

def words : List String := ["כיצד", "ירד:", "צפה", "אינה", "מטמאה", "לענין", "שרץ", "דתניא", "ספק", "טומאה", "צפה", "בין", "בכלים", "בין", "בקרקע", "טהורה", "ר\"ש", "אומר", "בכלים", "טמאה", "בקרקע", "טהורה"]

abbrev floatingImpure (rabbiShimon inVessel : Bool) := rabbiShimon && inVessel

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 16).take 1 = ["ר\"ש"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 8).take 8 = ["ספק", "טומאה", "צפה", "בין", "בכלים", "בין", "בקרקע", "טהורה"]) ∧
    (floatingImpure false v = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (v : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 18).take 4 = ["בכלים", "טמאה", "בקרקע", "טהורה"]) ∧
    (floatingImpure true v = v) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.FloatingImpurityInVesselsAndGround
