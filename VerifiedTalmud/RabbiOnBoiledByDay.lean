import VerifiedTalmud.Catalog
/-! 41b:12–14. Rabbi (Yehuda HaNasi) says “bashel” alone would cover boiling after dark; the doubled form prohibits even meat boiled while it was still day. The flags mark cooking by day and the doubled word. Had the verse taught only one thing it would say “bashel bashel” or “mevushal mevushal”; the mixed form teaches two things. The flags mark each of the two words. -/
namespace Talmud.RabbiOnBoiledByDay
open Catalog

def paragraph12 : List String := ["רבי", "אומר", "אקרא", "אני", "בשל", "מה", "ת\"ל", "מבושל", "שיכול", "אין", "לי", "אלא", "שבישלו", "משחשיכה", "בשלו", "מבעוד", "יום", "מנין", "תלמוד", "לומר", "בשל", "מבושל", "מכל", "מקום"]
def paragraph13 : List String := ["והאי", "בשל", "מבושל", "אפקיה", "רבי", "לצלי", "קדר", "ולשאר", "משקין"]
def paragraph14 : List String := ["אם", "כן", "לימא", "קרא", "או", "בשל", "בשל", "או", "מבושל", "מבושל", "מאי", "בשל", "מבושל", "שמעת", "מינה", "תרתי"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev forbiddenCooking (cookedByDay doubled : Bool) : Bool := !cookedByDay || doubled
abbrev lessons (bashel mevushal : Bool) : Nat := (if bashel then 1 else 0) + (if mevushal then 1 else 0)

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 0).take 2 = ["רבי", "אומר"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 14).take 4 = ["בשלו", "מבעוד", "יום", "מנין"]) ∧
    (forbiddenCooking true true = true ∧ forbiddenCooking true false = false ∧ forbiddenCooking false d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence  :
    (inPassage «rabi» = true ∧
     (words.drop 46).take 3 = ["שמעת", "מינה", "תרתי"]) ∧
    (lessons true true = 2 ∧ lessons true false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RabbiOnBoiledByDay
