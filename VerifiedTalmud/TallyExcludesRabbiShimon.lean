import VerifiedTalmud.Catalog
/-! 2b:5–6. The Mishnah counts four. The variables are the number listed and the number a dissenting view removes, none here. He holds that an intentional false oath about a deposit is not atoned for by an offering, which removes one case. Rabbi Shimon is taken as Rabbi Shimon bar Yoḥai. -/
namespace Talmud.TallyExcludesRabbiShimon
open Catalog

def paragraph5 : List String := ["תו", "הא", "דתנן", "ד'", "מביאין", "על", "הזדון", "כשגגה", "מניינא", "למה", "לי"]
def paragraph6 : List String := ["לאפוקי", "מדרבי", "שמעון", "דתניא", "רבי", "שמעון", "אומר", "שבועת", "הפקדון", "לא", "ניתן", "זדונה", "לכפרה", "אהכי", "תנא", "ד'"]

def words : List String := paragraph5 ++ paragraph6
abbrev bringsForIntent (listed excluded : Nat) : Nat := listed - excluded

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 15).take 4 = ["רבי", "שמעון", "אומר", "שבועת"]) else
  false

theorem textualCase (n e : Nat) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 4).take 7 = ["מביאין", "על", "הזדון", "כשגגה", "מניינא", "למה", "לי"]) ∧
    (n = 4 → e = 0 → bringsForIntent n e = 4) := by
  refine ⟨by decide, ?_⟩
  unfold bringsForIntent
  omega

theorem consequence (n e : Nat) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 18).take 6 = ["שבועת", "הפקדון", "לא", "ניתן", "זדונה", "לכפרה"]) ∧
    (n = 4 → e = 1 → bringsForIntent n e = 3) := by
  refine ⟨by decide, ?_⟩
  unfold bringsForIntent
  omega

end Talmud.TallyExcludesRabbiShimon
