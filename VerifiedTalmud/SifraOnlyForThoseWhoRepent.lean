import VerifiedTalmud.Catalog
/-! 13a:9–11. Offerings atone only for those who repent, and only for unwitting sins; the first flag marks repentance, the second an intentional sin. Although Yom Kippur reaches intentional sins too, it atones only for those who repent, intentional or not. -/
namespace Talmud.SifraOnlyForThoseWhoRepent
open Catalog

def paragraph9 : List String := ["דתניא", "יכול", "יהא", "יוה\"כ", "מכפר", "על", "שבים", "ועל", "שאינן", "שבים", "ודין", "הוא", "הואיל", "וחטאת", "ואשם", "מכפרין", "ויום", "הכפורים", "מכפר", "מה", "חטאת", "ואשם", "אין", "מכפרין", "אלא", "על", "השבים", "אף", "יוה\"כ", "אין", "מכפר", "אלא", "על", "השבים", "מה", "לחטאת", "ואשם", "שאין", "מכפרין", "על", "המזיד", "כשוגג", "תאמר", "ליוה\"כ", "שמכפר", "על", "המזיד", "כשוגג"]
def paragraph10 : List String := ["הואיל", "ומכפר", "על", "המזיד", "כשוגג", "יכפר", "על", "שבים", "ועל", "שאינן", "שבים", "תלמוד", "לומר", "(ויקרא", "כג,", "כז)", "אך", "חלק"]
def paragraph11 : List String := ["סתם", "סיפרא", "מני", "ר'", "יהודה", "וקאמר", "שבים", "אין", "לא", "שבים", "לא"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev offeringAtones (repented intentional : Bool) := repented && !intentional
abbrev dayAtones (repented intentional : Bool) := repented

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 69).take 2 = ["ר'", "יהודה"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 19).take 8 = ["מה", "חטאת", "ואשם", "אין", "מכפרין", "אלא", "על", "השבים"]) ∧
    (offeringAtones r true = false ∧ offeringAtones r false = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r i : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 71).take 6 = ["וקאמר", "שבים", "אין", "לא", "שבים", "לא"]) ∧
    (dayAtones r i = r ∧ dayAtones true true = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases i <;> decide

end Talmud.SifraOnlyForThoseWhoRepent
