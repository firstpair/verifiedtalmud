import VerifiedTalmud.Catalog
/-! 41a:6–7. The two flags are permission in the Temple and outside it. The first view denies both. Count the two terms the baraita explains. -/
namespace Talmud.ScabAndLichen
open Catalog

def paragraph6 : List String := ["וטומטום", "ואנדרוגינוס", "לא", "במקדש", "ולא", "במדינה", "ר\"ש", "אומר", "אין", "לך", "מום", "גדול", "מזה", "וחכמים", "אומרים", "אינו", "בכור", "אלא", "נגזז", "ונעבד:"]
def paragraph7 : List String := ["גמ׳", "וגרב", "לא", "והכתיב", "(ויקרא", "כב,", "כב)", "גרב", "באורייתא", "וחזזית", "לא", "והכתיב", "(ויקרא", "כב,", "כב)", "ילפת", "באורייתא", "ותניא", "גרב", "זה", "החרס", "ילפת", "זו", "חזזית", "המצרית", "ואמר", "ר\"ל", "למה", "נקרא", "שמה", "ילפת", "שמלפפת", "והולכת", "עד", "יום", "המיתה"]

def words : List String := paragraph6 ++ paragraph7
abbrev slaughteredAsBlemished (temple province : Bool) := temple || province

theorem textualCase (t p : Bool) :
    ((words.drop 2).take 4 = ["לא", "במקדש", "ולא", "במדינה"]) ∧
    (slaughteredAsBlemished false false = false ∧ (slaughteredAsBlemished t p = false ↔ t = false ∧ p = false)) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases p <;> decide

theorem consequence (g y : Nat) :
    ((words.drop 38).take 7 = ["גרב", "זה", "החרס", "ילפת", "זו", "חזזית", "המצרית"]) ∧
    (g = 1 → y = 1 → g + y = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ScabAndLichen
