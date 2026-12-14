import VerifiedTalmud.Catalog
/-! 14a:16–17. One born during the festival, for no prison is greater than the womb. Born earlier, no. Whoever may shave on the festival may shave in mourning, and whoever may not on the one may not in the other. Rabbi Pineḥas, who raises it, is left unnamed. -/
namespace Talmud.InfantBornOnTheFestival
open Catalog

def paragraph16 : List String := ["אמר", "שמואל", "קטן", "הנולד", "במועד", "מותר", "לגלח", "במועד", "שאין", "לך", "בית", "האסורין", "גדול", "מזה", "במועד", "אין", "מעיקרא", "לא"]
def paragraph17 : List String := ["מתיב", "ר'", "פנחס", "כל", "אלו", "שאמרו", "מותר", "לגלח", "במועד", "מותר", "לגלח", "בימי", "אבלו", "הא", "אסור", "לגלח", "במועד", "אסור", "לגלח", "בימי", "אבלו"]

def words : List String := paragraph16 ++ paragraph17
abbrev mayCut (infant bornDuringFestival : Bool) := infant && bornDuringFestival
abbrev consistent (onFestival inMourning : Bool) := onFestival == inMourning

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 0).take 4 = ["אמר", "שמואל", "קטן", "הנולד"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 8).take 6 = ["שאין", "לך", "בית", "האסורין", "גדול", "מזה"]) ∧
    (mayCut true b = true ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (f m : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 24).take 7 = ["מותר", "לגלח", "במועד", "מותר", "לגלח", "בימי", "אבלו"]) ∧
    (consistent f m = true ↔ f = m) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases m <;> decide

end Talmud.InfantBornOnTheFestival
