import VerifiedTalmud.Catalog
/-! 37a:10–13. The first is raised and slaughtered and the second is fed where it is. By artifice both are raised. The two tannaim are abbreviated in the text and are not modeled as people. -/
namespace Talmud.AnimalAndYoungInThePit
open Catalog

def paragraph10 : List String := ["אמר", "רב", "יוסף", "לא", "קשיא", "הא", "ר\"א", "הא", "ר'", "יהושע"]
def paragraph11 : List String := ["דתניא", "אותו", "ואת", "בנו", "שנפלו", "לבור", "ר\"א", "אומר", "מעלה", "את", "הראשון", "על", "מנת", "לשוחטו", "ושוחטו", "והשני", "עושה", "לו", "פרנסה", "במקומו", "כדי", "שלא", "ימות"]
def paragraph12 : List String := ["ר'", "יהושע", "אומר", "מעלה", "את", "הראשון", "ע\"מ", "לשוחטו", "ואינו", "שוחטו", "וחוזר", "ומערים", "ומעלה", "השני", "רצה", "זה", "שוחט", "רצה", "זה", "שוחט"]
def paragraph13 : List String := ["א\"ל", "אביי", "ממאי", "דילמא", "עד", "כאן", "לא", "קאמר", "ר\"א", "התם", "אלא", "דאפשר", "בפרנסה", "אבל", "הכא", "דלא", "אפשר", "בפרנסה", "לא"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13


def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 0).take 3 = ["אמר", "רב", "יוסף"]) else
  if p = «abaye» then decide ((words.drop 54).take 2 = ["אביי", "ממאי"]) else
  false

theorem textualCase (t r : Nat) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 18).take 7 = ["מעלה", "את", "הראשון", "על", "מנת", "לשוחטו", "ושוחטו"]) ∧
    (t = 2 → r = 1 → t - r = 1) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (e j : Nat) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 43).take 4 = ["וחוזר", "ומערים", "ומעלה", "השני"]) ∧
    (e = 1 → j = 2 → j - e = 1) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.AnimalAndYoungInThePit
