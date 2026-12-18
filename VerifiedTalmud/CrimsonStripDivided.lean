import VerifiedTalmud.Catalog
/-! 67a:2. The first flag picks Rabbi Shimon’s view. From the push. -/
namespace Talmud.CrimsonStripDivided
open Catalog

def words : List String := ["מה", "היה", "עושה", "חולק", "לשון", "של", "זהורית", "חציו", "קשור", "בסלע", "וחציו", "קשור", "בין", "שני", "קרניו", "ודחפו", "לאחוריו", "והוא", "מתגלגל", "ויורד", "ולא", "היה", "מגיע", "לחצי", "ההר", "עד", "שנעשה", "אברים", "אברים", "בא", "וישב", "לו", "תחת", "סוכה", "אחרונה", "עד", "שתחשך", "ומאימתי", "מטמא", "בגדים", "משיצא", "חוץ", "לחומת", "ירושלים", "ר'", "שמעון", "אומר", "משעת", "דחייתו", "לצוק"]

abbrev defiles3045 (shimon pushed outsideWall : Bool) : Bool := if shimon then pushed else outsideWall

theorem textualCase  :
    ((words.drop 37).take 7 = ["ומאימתי", "מטמא", "בגדים", "משיצא", "חוץ", "לחומת", "ירושלים"]) ∧
    (defiles3045 false false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 44).take 6 = ["ר'", "שמעון", "אומר", "משעת", "דחייתו", "לצוק"]) ∧
    (defiles3045 true true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CrimsonStripDivided
