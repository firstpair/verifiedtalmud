import VerifiedTalmud.Catalog
/-! 99a:11–14. The flags record whether the ruling follows Rabbi Meir, whether the jewelry is finished, and whether other money reached her hand. Rabbi Meir holds her betrothed once he made them; the Rabbis wait for money to reach her hand. The same definition. Without other money, whether she is betrothed by finished work turns entirely on the view that the craftsman owns his enhancement, which this reading gives to Rabbi Meir. -/
namespace Talmud.JewelryAsBetrothal
open Catalog

def paragraph11 : List String := ["לימא", "כתנאי", "עשה", "לי", "שירים", "נזמין", "וטבעות", "ואקדש", "לך", "כיון", "שעשאן", "מקודשת", "דברי", "רבי", "מאיר", "וחכמים", "אומרים", "אינה", "מקודשת", "עד", "שיגיע", "ממון", "לידה"]
def paragraph12 : List String := ["מאי", "ממון", "אילימא", "אותו", "ממון", "מכלל", "דר\"מ", "סבר", "אותו", "ממון", "לא", "אלא", "במאי", "מקדשא", "אלא", "פשיטא", "מאי", "ממון", "ממון", "אחר"]
def paragraph13 : List String := ["וסברוה", "דכולי", "עלמא", "ישנה", "לשכירות", "מתחילה", "ועד", "סוף", "ודכולי", "עלמא", "המקדש", "במלוה", "אינה", "מקודשת"]
def paragraph14 : List String := ["מאי", "לאו", "באומן", "קונה", "בשבח", "כלי", "קמיפלגי", "דר\"מ", "סבר", "אומן", "קונה", "בשבח", "כלי", "ורבנן", "סברי", "אין", "אומן", "קונה", "בשבח", "כלי"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14
abbrev betrothed (meirView madeThem moneyReached : Bool) := moneyReached || (meirView && madeThem)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 13).take 2 = ["רבי", "מאיר"]) else
  false

theorem textualCase (t m : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 9).take 6 = ["כיון", "שעשאן", "מקודשת", "דברי", "רבי", "מאיר"]) ∧
    (betrothed true true m = true ∧ betrothed false t m = m) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases m <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 64).take 6 = ["דר\"מ", "סבר", "אומן", "קונה", "בשבח", "כלי"]) ∧
    (betrothed r true false = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.JewelryAsBetrothal
