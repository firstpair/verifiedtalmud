import VerifiedTalmud.Catalog
/-! 90a:1. He does not violate it, since the cow may not eat teruma; but for appearances he hangs food in her mouth. The first flag marks teruma, the second the concern for appearance. Code 1 is a basket of the same kind, 2 vetch. Rabbi Shimon ben Yoḥai: vetch, which is best for her. -/
namespace Talmud.MuzzlingAndHangingVetch
open Catalog

def words : List String := ["והדשות", "בתרומה", "ומעשר", "אינו", "עובר", "משום", "בל", "תחסום", "אבל", "מפני", "מראית", "העין", "מביא", "בול", "מאותו", "המין", "ותולה", "לה", "בטרסקלין", "שבפיה", "ר\"ש", "בן", "יוחאי", "אומר", "מביא", "כרשינים", "ותולה", "לה", "שהכרשינים", "יפות", "לה", "מן", "הכל"]

abbrev hangs (p : Person) : Nat := if p = «shimon-bar-yochai» then 2 else 1
abbrev violates (terumah appearance : Bool) : Bool := !terumah && appearance

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 20).take 3 = ["ר\"ש", "בן", "יוחאי"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 3).take 5 = ["אינו", "עובר", "משום", "בל", "תחסום"]) ∧
    (violates true a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 24).take 4 = ["מביא", "כרשינים", "ותולה", "לה"]) ∧
    (hangs «shimon-bar-yochai» = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MuzzlingAndHangingVetch
