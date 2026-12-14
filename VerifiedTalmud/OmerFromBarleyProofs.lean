import VerifiedTalmud.Catalog
/-! 84a:10–12. The first flag marks the shared word “in the ear”, the second that the grain in the ear in Egypt was barley. Both together carry barley over to the omer. The flags mark individual offerings of wheat and of barley and public offerings of wheat and of barley. Individuals bring both kinds; if the omer were wheat, the public would bring no barley offering and the pattern would break. -/
namespace Talmud.OmerFromBarleyProofs
open Catalog

def paragraph10 : List String := ["מותיב", "רבה", "(ויקרא", "ב,", "יד)", "ואם", "תקריב", "מנחת", "בכורים", "במנחת", "העומר", "הכתוב", "מדבר", "מהיכן", "היא", "באה", "מן", "השעורים", "אתה", "אומר", "מן", "השעורים", "או", "אינו", "אלא", "מן", "החיטין"]
def paragraph11 : List String := ["רבי", "אליעזר", "אומר", "נאמר", "(שמות", "ט,", "לא)", "אביב", "במצרים", "ונאמר", "(ויקרא", "ב,", "יד)", "אביב", "לדורות", "מה", "אביב", "האמור", "במצרים", "שעורים", "אף", "אביב", "האמור", "לדורות", "אינו", "בא", "אלא", "מן", "השעורים"]
def paragraph12 : List String := ["רבי", "עקיבא", "אומר", "מצינו", "יחיד", "שמביא", "חובתו", "מן", "החיטין", "ומביא", "חובתו", "מן", "השעורין", "ואף", "ציבור", "מביא", "חובתו", "מן", "החיטין", "ומביא", "חובתו", "מן", "השעורין", "אם", "אתה", "אומר", "מן", "החיטין", "לא", "מצינו", "ציבור", "שמביא", "חובתו", "מן", "השעורין"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev barleyByAnalogy (sameWord egyptBarley : Bool) := sameWord && egyptBarley
abbrev samePattern (indivWheat indivBarley pubWheat pubBarley : Bool) := (indivWheat == pubWheat) && (indivBarley == pubBarley)

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 0).take 2 = ["מותיב", "רבה"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 27).take 4 = ["רבי", "אליעזר", "אומר", "נאמר"]) else
  if p = «rabbi-akiva» then decide ((words.drop 56).take 4 = ["רבי", "עקיבא", "אומר", "מצינו"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 42).take 5 = ["מה", "אביב", "האמור", "במצרים", "שעורים"]) ∧
    (barleyByAnalogy true true = true ∧ barleyByAnalogy false e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (p w : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 84).take 7 = ["לא", "מצינו", "ציבור", "שמביא", "חובתו", "מן", "השעורין"]) ∧
    (samePattern true true true p = p ∧ samePattern true true w true = w) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases w <;> decide

end Talmud.OmerFromBarleyProofs
