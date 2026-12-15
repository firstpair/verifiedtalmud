import VerifiedTalmud.Catalog
/-! 17b:2–3. The flag marks a child like Rabbi Shimon; the number counts refutations of his a fortiori chain. Rava praises him even though the chain can be refuted, so the number does not change the verdict. ר"ש in this baraita is taken as Rabbi Shimon bar Yoḥai. The flags mark that first fruits are stricter in being forbidden to non-priests and that second tithe is stricter in being forbidden to an acute mourner. With a stringency on each side the a fortiori is refuted. -/
namespace Talmud.RavaPraisesRabbiShimonsChain
open Catalog

def paragraph2 : List String := ["אמר", "רבא", "דילידא", "אימיה", "כר\"ש", "תיליד", "ואי", "לא", "לא", "תיליד", "ואע\"ג", "דאית", "להו", "פירכא"]
def paragraph3 : List String := ["מאי", "חומרא", "דבכורים", "ממעשר", "שכן", "אסורים", "לזרים", "אדרבה", "מעשר", "חמור", "שכן", "אסור", "לאונן"]

def words : List String := paragraph2 ++ paragraph3
abbrev worthBearing (likeShimon : Bool) (refutations : Nat) : Bool := likeShimon
abbrev refutable (stricterOneWay stricterOtherWay : Bool) : Bool := stricterOneWay && stricterOtherWay

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 4).take 1 = ["כר\"ש"]) else
  false

theorem textualCase (s : Bool) (n : Nat) :
    (inPassage «rava» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 6).take 4 = ["ואי", "לא", "לא", "תיליד"]) ∧
    (worthBearing s n = s) := by
  refine ⟨by decide, ?_⟩
  rfl

theorem consequence (a b : Bool) :
    (inPassage «rava» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 21).take 6 = ["אדרבה", "מעשר", "חמור", "שכן", "אסור", "לאונן"]) ∧
    (refutable a b = true ↔ a = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.RavaPraisesRabbiShimonsChain
