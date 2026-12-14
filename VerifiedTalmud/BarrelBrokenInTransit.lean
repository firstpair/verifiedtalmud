import VerifiedTalmud.Catalog
/-! 82b:3. Whether he is an unpaid or a paid bailee, he takes an oath and is exempt. The first flag marks a paid bailee; the second Rabbi Eliezer’s doubt. Rabbi Eliezer wonders whether both can take the oath; an unpaid bailee certainly can. Rabbi Eliezer of the mishna is taken to be Rabbi Eliezer ben Hyrcanus. -/
namespace Talmud.BarrelBrokenInTransit
open Catalog

def words : List String := ["מתני׳", "המעביר", "חבית", "ממקום", "למקום", "ושברה", "בין", "ש\"ח", "בין", "שומר", "שכר", "ישבע", "רבי", "אליעזר", "אומר", "זה", "וזה", "ישבע", "ותמיה", "אני", "אם", "יכולין", "זה", "וזה", "לישבע:"]

abbrev exemptByOath (paid eliezerDoubts : Bool) := !paid || !eliezerDoubts

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 12).take 3 = ["רבי", "אליעזר", "אומר"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 6).take 6 = ["בין", "ש\"ח", "בין", "שומר", "שכר", "ישבע"]) ∧
    (exemptByOath p false = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 18).take 6 = ["ותמיה", "אני", "אם", "יכולין", "זה", "וזה"]) ∧
    (exemptByOath false d = true ∧ exemptByOath true true = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.BarrelBrokenInTransit
