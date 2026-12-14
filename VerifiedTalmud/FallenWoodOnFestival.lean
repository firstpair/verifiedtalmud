import VerifiedTalmud.Catalog
/-! 4b:2–3. Count the fallen wood and the prepared wood added to it. The remedy rests on the permitted wood being the majority. Number the Sabbath and the festival as consecutive days. Wood that fell on the first is forbidden on the second. -/
namespace Talmud.FallenWoodOnFestival
open Catalog

def paragraph2 : List String := ["אמר", "רבי", "יוחנן", "עצים", "שנשרו", "מן", "הדקל", "בשבת", "אסור", "להסיקן", "ביום", "טוב", "ואל", "תשיבני", "ביצה", "מאי", "טעמא", "ביצה", "משום", "דביומא", "נמי", "חזיא", "לגומעה", "ולא", "קא", "שרי", "לה", "עד", "למחר", "מידע", "ידיע", "דבת", "יומא", "אסורה", "עצים", "דלא", "חזו", "ליומייהו", "אי", "שרי", "להו", "למחר", "אתי", "למימר", "ביומייהו", "נמי", "שרו", "ואתמול", "משום", "שבת", "הוא", "דלא", "חזו", "להסקה"]
def paragraph3 : List String := ["אמר", "רב", "מתנה", "עצים", "שנשרו", "מן", "הדקל", "לתוך", "התנור", "ביום", "טוב", "מרבה", "עליהם", "עצים", "מוכנים", "ומסיקן", "והא", "קא", "מהפך", "באיסורא", "כיון", "דרובא", "דהיתרא", "נינהו", "כי", "קא", "מהפך", "בהיתרא", "קא", "מהפך"]

def words : List String := paragraph2 ++ paragraph3


def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 2).take 1 = ["יוחנן"]) else
  if p = «rav-matenah» then decide ((words.drop 56).take 1 = ["מתנה"]) else
  false

theorem textualCase (fallen ready : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-matenah» = true ∧
     (words.drop 65).take 5 = ["מרבה", "עליהם", "עצים", "מוכנים", "ומסיקן"] ∧
     (words.drop 74).take 4 = ["כיון", "דרובא", "דהיתרא", "נינהו"]) ∧
    (fallen < ready → fallen * 2 < fallen + ready) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (s f : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-matenah» = true ∧
     (words.drop 3).take 9 = ["עצים", "שנשרו", "מן", "הדקל", "בשבת", "אסור", "להסיקן", "ביום", "טוב"]) ∧
    (f = s + 1 → s < f) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.FallenWoodOnFestival
