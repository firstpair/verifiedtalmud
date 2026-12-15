import VerifiedTalmud.Catalog
/-! 11b:11–12. One witness says he ate forbidden fat and he says “I did not eat”: he is exempt because he contradicts; were he silent he would be liable. The flags mark two witnesses, his denial and Rabbi Meir’s view. Rabbi Meir (ר"מ) says contradicting two witnesses is no contradiction, so he brings a sin offering; for the Rabbis he is exempt. -/
namespace Talmud.MeirDeniesTheDenial
open Catalog

def paragraph11 : List String := ["אימא", "מציעתא", "עד", "אומר", "אכל", "והוא", "אומר", "לא", "אכלתי", "טעמא", "דמכחיש", "ליה", "אבל", "שתיק", "מיחייב", "וכ\"ש", "תרי"]
def paragraph12 : List String := ["אלא", "דקמכחיש", "להו", "מני", "ר\"מ", "היא", "דאמר", "הכחשה", "דבי", "תרי", "לאו", "הכחשה", "היא", "אבל", "לרבנן", "פטור"]

def words : List String := paragraph11 ++ paragraph12
abbrev liable (twoWitnesses denies meirView : Bool) : Bool := !denies || (twoWitnesses && meirView)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 21).take 1 = ["ר\"מ"]) else
  false

theorem textualCase (t m : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 9).take 6 = ["טעמא", "דמכחיש", "ליה", "אבל", "שתיק", "מיחייב"]) ∧
    (liable false true m = false ∧ liable t false m = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases m <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 24).take 6 = ["הכחשה", "דבי", "תרי", "לאו", "הכחשה", "היא"]) ∧
    (liable true d true = true ∧ liable true true false = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.MeirDeniesTheDenial
