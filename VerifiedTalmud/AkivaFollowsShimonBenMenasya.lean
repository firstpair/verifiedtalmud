import VerifiedTalmud.Catalog
/-! 7a:5–6. The Gemara suggests they disagree as Rabbi Shimon ben Menasya and the Rabbis do, about a commoner’s ox that gores a consecrated ox. The first flag marks Rabbi Shimon ben Menasya’s view, the second a consecrated victim. Rabbi Akiva (written ר"ע, the project convention) follows Rabbi Shimon ben Menasya and holds the owner liable; Rabbi Yishmael follows the Rabbis, for whom he is liable only when the victim is not consecrated. -/
namespace Talmud.AkivaFollowsShimonBenMenasya
open Catalog

def paragraph5 : List String := ["אי", "הכי", "ר'", "ישמעאל", "ור\"ע", "ממאי", "דבעידית", "דניזק", "וזיבורית", "דמזיק", "פליגי", "דלמא", "דכ\"ע", "בדניזק", "שיימינן", "והכא", "בפלוגתא", "דר\"ש", "בן", "מנסיא", "ורבנן", "קמפלגי"]
def paragraph6 : List String := ["ר\"ע", "סבר", "כר\"ש", "בן", "מנסיא", "ור'", "ישמעאל", "סבר", "כרבנן"]

def words : List String := paragraph5 ++ paragraph6
abbrev liableToTemple (smView goredConsecrated : Bool) : Bool := !goredConsecrated || smView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 0).take 4 = ["אי", "הכי", "ר'", "ישמעאל"]) else
  if p = «rabbi-akiva» then decide ((words.drop 22).take 2 = ["ר\"ע", "סבר"]) else
  if p = «rabbi-shimon-b-menasya» then decide ((words.drop 24).take 3 = ["כר\"ש", "בן", "מנסיא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-shimon-b-menasya» = true ∧
     (words.drop 15).take 7 = ["והכא", "בפלוגתא", "דר\"ש", "בן", "מנסיא", "ורבנן", "קמפלגי"]) ∧
    (liableToTemple true true ≠ liableToTemple false true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (g : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-shimon-b-menasya» = true ∧
     (words.drop 27).take 4 = ["ור'", "ישמעאל", "סבר", "כרבנן"]) ∧
    (liableToTemple false g = !g ∧ liableToTemple true g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.AkivaFollowsShimonBenMenasya
