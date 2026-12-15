import VerifiedTalmud.Catalog
/-! 31a:12–13. One kav of ḥomton in a kor of grain; a kor is 180 kavs, so the admixture is one part in 180. The school is that of Rabbi Yishmael ben Elisha, written ר"י here. The first flag marks Torah, the second fear of Heaven, which his statement goes on to require. Torah without fear of Heaven is not enough. -/
namespace Talmud.AKavOfChomtonInAKor
open Catalog

def paragraph12 : List String := ["תנא", "דבי", "ר\"י", "מערב", "אדם", "קב", "חומטון", "בכור", "של", "תבואה", "ואינו", "חושש:"]
def paragraph13 : List String := ["אמר", "רבה", "בר", "רב", "הונא", "כל", "אדם", "שיש", "בו", "תורה", "ואין", "בו"]

def words : List String := paragraph12 ++ paragraph13
abbrev kavsPerKor : Nat := 180
abbrev worthy (torah fear : Bool) : Bool := torah && fear

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 2).take 1 = ["ר\"י"]) else
  if p = «rabbah-b-rav-huna» then decide ((words.drop 13).take 4 = ["רבה", "בר", "רב", "הונא"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 3).take 7 = ["מערב", "אדם", "קב", "חומטון", "בכור", "של", "תבואה"]) ∧
    (n = kavsPerKor → 1 * 180 = n) := by
  refine ⟨by decide, ?_⟩
  intro h
  subst h
  rfl

theorem consequence (t f : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 17).take 7 = ["כל", "אדם", "שיש", "בו", "תורה", "ואין", "בו"]) ∧
    (worthy true f = f ∧ worthy t false = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases f <;> decide

end Talmud.AKavOfChomtonInAKor
