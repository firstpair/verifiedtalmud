import VerifiedTalmud.Catalog
/-! 66b:1–2. The flags mark an animal consecrated before it reached the courtyard and use of the animal on the way. Hillel brought it unconsecrated and consecrated it in the courtyard, so whatever it did on the way was not misuse of consecrated property. The flags mark Shabbat and a Festival. The mishna forbids consecrating on a Festival and, a fortiori, on Shabbat, so the Paschal lambs could not be consecrated on that day. -/
namespace Talmud.HillelConsecratedInTheCourtyard
open Catalog

def paragraph1 : List String := ["והא", "קא", "עביד", "עבודה", "בקדשים", "כהלל", "דתניא", "אמרו", "עליו", "על", "הלל", "מימיו", "לא", "מעל", "אדם", "בעולתו", "אלא", "מביאה", "חולין", "לעזרה", "ומקדישה", "וסומך", "ידו", "עליה", "ושוחטה"]
def paragraph2 : List String := ["פסח", "בשבת", "היכי", "מצי", "מקדיש", "ליה", "והתנן", "אין", "מקדישין", "ואין", "מעריכין", "ואין", "מחרימין", "ואין", "מגביהין", "תרומה", "ומעשרות", "כל", "אלו", "ביום", "טוב", "אמרו", "קל", "וחומר", "בשבת"]

def words : List String := paragraph1 ++ paragraph2
abbrev misuse (consecratedBeforeArrival usedOnTheWay : Bool) : Bool := consecratedBeforeArrival && usedOnTheWay
abbrev mayConsecrateToday (shabbat festival : Bool) : Bool := !shabbat && !festival

def inPassage (p : Person) : Bool :=
  if p = «hillel» then decide ((words.drop 10).take 1 = ["הלל"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «hillel» = true ∧
     (words.drop 17).take 4 = ["מביאה", "חולין", "לעזרה", "ומקדישה"]) ∧
    (misuse false u = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (s f : Bool) :
    (inPassage «hillel» = true ∧
     (words.drop 32).take 4 = ["אין", "מקדישין", "ואין", "מעריכין"]) ∧
    (mayConsecrateToday s true = false ∧ mayConsecrateToday true f = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases f <;> decide

end Talmud.HillelConsecratedInTheCourtyard
