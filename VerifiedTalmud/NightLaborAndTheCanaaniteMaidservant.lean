import VerifiedTalmud.Catalog
/-! 15a:11–12. A hired worker works only by day; the Hebrew slave works by day and by night, so for one day shift of the hired worker the slave serves two. The flags mark that the slave must fare well with his master (food and drink as the master) and that the verse speaks of service at night. Since actual night labor contradicts “he fares well with you”, the night service is the Canaanite maidservant given to him. Plain Rabbi Yitzḥak is taken to be the catalog’s rabbi-yitzhak. -/
namespace Talmud.NightLaborAndTheCanaaniteMaidservant
open Catalog

def paragraph11 : List String := ["ואידך", "מכי", "משנה", "שכר", "שכיר", "נפקא", "דתניא", "(דברים", "טו,", "יח)", "כי", "משנה", "שכר", "שכיר", "עבדך", "שכיר", "אינו", "עובד", "אלא", "ביום", "עבד", "עברי", "עובד", "בין", "ביום", "ובין", "בלילה"]
def paragraph12 : List String := ["וכי", "תעלה", "על", "דעתך", "שעבד", "עברי", "עובד", "בין", "ביום", "ובין", "בלילה", "והלא", "כבר", "נאמר", "(דברים", "טו,", "טז)", "כי", "טוב", "לו", "עמך", "עמך", "במאכל", "עמך", "במשתה", "וא\"ר", "יצחק", "מכאן", "שרבו", "מוסר", "לו", "שפחה", "כנענית"]

def words : List String := paragraph11 ++ paragraph12
abbrev slaveShifts (hiredShifts : Nat) : Nat := hiredShifts + hiredShifts
abbrev masterGivesMaidservant (heFaresWell worksAtNight : Bool) : Bool := heFaresWell && worksAtNight

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 53).take 1 = ["יצחק"]) else
  false

theorem textualCase (h : Nat) :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 20).take 7 = ["עבד", "עברי", "עובד", "בין", "ביום", "ובין", "בלילה"]) ∧
    (h = 1 → slaveShifts h = 2) := by
  refine ⟨by decide, ?_⟩
  intro e
  subst e
  rfl

theorem consequence (f n : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 54).take 6 = ["מכאן", "שרבו", "מוסר", "לו", "שפחה", "כנענית"]) ∧
    (masterGivesMaidservant f n = true ↔ f = true ∧ n = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases n <;> decide

end Talmud.NightLaborAndTheCanaaniteMaidservant
