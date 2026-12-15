import VerifiedTalmud.Catalog
/-! 49a:10–11. Perhaps all appraise by the injured party’s land, and they repeat the dispute of Rabbi Shimon ben Menasya and the Rabbis on an ordinary ox that damages Temple property. The flag marks his view; the number is the damage. Rabbi Akiva holds with Rabbi Shimon ben Menasya that the Temple collects in full; Rabbi Yishmael holds with the Rabbis that nothing is paid. -/
namespace Talmud.AkivaWithShimonBenMenasya
open Catalog

def paragraph10 : List String := ["אי", "הכי", "ממאי", "דבעידית", "דניזק", "כזיבורית", "דמזיק", "פליגי", "דלמא", "דכ\"ע", "בדניזק", "שיימינן", "והכא", "בפלוגתא", "דר\"ש", "בן", "מנסיא", "ורבנן", "קמיפלגי"]
def paragraph11 : List String := ["דר\"ע", "סבר", "לה", "כר\"ש", "בן", "מנסיא", "ור'", "ישמעאל", "סבר", "לה", "כרבנן"]

def words : List String := paragraph10 ++ paragraph11
abbrev templePaid (followsMenasya : Bool) (damage : Nat) : Nat := if followsMenasya then damage else 0

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-menasya» then decide ((words.drop 14).take 3 = ["דר\"ש", "בן", "מנסיא"]) else
  if p = «rabbi-akiva» then decide ((words.drop 19).take 1 = ["דר\"ע"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 25).take 2 = ["ור'", "ישמעאל"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-shimon-b-menasya» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 13).take 6 = ["בפלוגתא", "דר\"ש", "בן", "מנסיא", "ורבנן", "קמיפלגי"]) ∧
    (templePaid true 4 = 4 ∧ templePaid false 4 = 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Nat) :
    (inPassage «rabbi-shimon-b-menasya» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 19).take 11 = ["דר\"ע", "סבר", "לה", "כר\"ש", "בן", "מנסיא", "ור'", "ישמעאל", "סבר", "לה", "כרבנן"]) ∧
    (templePaid true d + templePaid false d = d) := by
  refine ⟨by decide, ?_⟩
  simp [templePaid]

end Talmud.AkivaWithShimonBenMenasya
