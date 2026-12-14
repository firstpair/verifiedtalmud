import VerifiedTalmud.Catalog
/-! 53a:7–8. The flags mark halitza and its being performed with the woman who received the betrothal. Shmuel says her rival is not freed then. The flags mark the past tense “he performed” and a prescribed practice. The mishna says “performed”, after the fact, not “should perform”, so it does not refute Rav Yosef. -/
namespace Talmud.HalitzaWithTheBetrothedYevama
open Catalog

def paragraph7 : List String := ["כיצד", "מאמר", "לזו", "וכו':", "לימא", "מסייע", "ליה", "לשמואל", "דאמר", "שמואל", "חלץ", "לבעלת", "מאמר", "לא", "נפטרה", "צרתה"]
def paragraph8 : List String := ["ותיובתא", "דרב", "יוסף", "מי", "קתני", "חולץ", "חלץ", "קתני", "דיעבד:"]

def words : List String := paragraph7 ++ paragraph8
abbrev rivalFreed (halitza withMaamarWife : Bool) := halitza && !withMaamarWife
abbrev afterTheFact (pastTense : Bool) (prescribed : Bool) := pastTense && !prescribed

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 8).take 2 = ["דאמר", "שמואל"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 17).take 2 = ["דרב", "יוסף"]) else
  false

theorem textualCase  :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 10).take 6 = ["חלץ", "לבעלת", "מאמר", "לא", "נפטרה", "צרתה"]) ∧
    (rivalFreed true true = false ∧ rivalFreed true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 19).take 5 = ["מי", "קתני", "חולץ", "חלץ", "קתני"]) ∧
    (afterTheFact true false = true ∧ afterTheFact p true = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.HalitzaWithTheBetrothedYevama
