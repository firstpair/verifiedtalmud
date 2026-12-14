import VerifiedTalmud.Catalog
/-! 13a:2–4. The first flag marks one of the sins the baraita lists (casting off the yoke, distorting the Torah, annulling circumcision), the second that he repented. Rabbi holds that Yom Kippur atones for other sins even without repentance, but for these only when he repented; plain Rabbi in this Gemara is Rabbi Yehuda HaNasi, as the English says. The first flag marks repentance, the second that he has died. The Rabbis read the doubled verb as excision in this world and the next, and “his sin is upon him” as teaching that repentance followed by death cleanses him; repentance alone or death alone is not modeled as enough. -/
namespace Talmud.KaretBeforeAndAfterYomKippur
open Catalog

def paragraph2 : List String := ["מאי", "טעמא", "דרבי", "דתניא", "(במדבר", "טו,", "לא)", "כי", "דבר", "ה'", "בזה", "זה", "הפורק", "עול", "ומגלה", "פנים", "בתורה", "ואת", "מצותו", "הפר", "זה", "המפר", "ברית", "בבשר", "(במדבר", "טו,", "לא)", "הכרת", "תכרת", "הכרת", "לפני", "יוה\"כ", "תכרת", "לאחר", "יוה\"כ"]
def paragraph3 : List String := ["יכול", "אפילו", "עשה", "תשובה", "ת\"ל", "(במדבר", "טו,", "לא)", "עונה", "בה", "לא", "אמרתי", "אלא", "בזמן", "שעונה", "בה"]
def paragraph4 : List String := ["ורבנן", "הכרת", "בעולם", "הזה", "תכרת", "לעולם", "הבא", "עונה", "בה", "שאם", "עשה", "תשובה", "ומת", "מיתה", "ממרקת"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev dayAtones (rebellious repented : Bool) := !rebellious || repented
abbrev cleansed (repented died : Bool) := repented && died

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 2).take 1 = ["דרבי"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 11).take 6 = ["זה", "הפורק", "עול", "ומגלה", "פנים", "בתורה"]) ∧
    (dayAtones true false = false ∧ dayAtones true true = true ∧ dayAtones false r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 52).take 6 = ["הכרת", "בעולם", "הזה", "תכרת", "לעולם", "הבא"]) ∧
    (cleansed true true = true ∧ cleansed true false = false ∧ cleansed false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.KaretBeforeAndAfterYomKippur
