import VerifiedTalmud.Catalog
/-! 20a:1–2. The flag records holding like Rabbi Meir, the view the Gemara assigns to Rabbi Yishmael. The flag marks a majority that depends on an act. -/
namespace Talmud.MajorityDependingOnAct
open Catalog

def paragraph1 : List String := ["מחוורתא", "ר'", "ישמעאל", "כרבי", "מאיר", "סבירא", "ליה", "דחייש", "למיעוטא"]
def paragraph2 : List String := ["רבינא", "אמר", "אפילו", "תימא", "רבנן", "כי", "אזלי", "רבנן", "בתר", "רובא", "ברובא", "דלא", "תלי", "במעשה", "אבל", "רובא", "דתלי", "במעשה", "לא"]

def words : List String := paragraph1 ++ paragraph2
abbrev minorityConcern (likeMeir : Bool) := likeMeir
abbrev followMajority (dependsOnAct : Bool) := !dependsOnAct

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 2).take 1 = ["ישמעאל"]) else
  if p = «rabbi-meir» then decide ((words.drop 4).take 1 = ["מאיר"]) else
  if p = «ravina-(i)» then decide ((words.drop 9).take 1 = ["רבינא"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 3).take 6 = ["כרבי", "מאיר", "סבירא", "ליה", "דחייש", "למיעוטא"]) ∧
    (minorityConcern m = true ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 19).take 4 = ["ברובא", "דלא", "תלי", "במעשה"] ∧
     (words.drop 23).take 5 = ["אבל", "רובא", "דתלי", "במעשה", "לא"]) ∧
    (followMajority d = true ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.MajorityDependingOnAct
