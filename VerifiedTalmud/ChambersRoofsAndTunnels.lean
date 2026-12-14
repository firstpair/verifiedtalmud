import VerifiedTalmud.Catalog
/-! 86a:5–6. The first flag marks a chamber built in the sacred area, the second a roof level with the courtyard floor. The first flag marks a chamber opening to the sacred area; the second a tunnel opening to the Temple Mount, which Rabbi Yoḥanan meant. -/
namespace Talmud.ChambersRoofsAndTunnels
open Catalog

def paragraph5 : List String := ["ת\"ש", "הלשכות", "הבנויות", "בקודש", "ופתוחות", "לחול", "תוכן", "חול", "וגגותיהן", "קודש", "תרגמא", "רב", "חסדא", "בשגגותיהן", "שוין", "לקרקע", "עזרה"]
def paragraph6 : List String := ["אי", "הכי", "אימא", "סיפא", "בנויות", "בחול", "ופתוחות", "לקודש", "תוכן", "קודש", "וגגותיהן", "חול", "ואי", "ס\"ד", "בשגגותיהן", "שוין", "לקרקע", "עזרה", "הויא", "לה", "מחילות", "וא\"ר", "יוחנן", "מחילות", "לא", "נתקדשו", "כי", "קאמר", "רבי", "יוחנן", "בפתוחות", "להר", "הבית", "כי", "תניא", "ההיא", "בפתוחות", "לעזרה"]

def words : List String := paragraph5 ++ paragraph6
abbrev roofSanctified (builtInHoly levelWithCourt : Bool) := builtInHoly && levelWithCourt
abbrev interiorHoly (opensToHoly tunnelToMount : Bool) := opensToHoly && !tunnelToMount

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 10).take 3 = ["תרגמא", "רב", "חסדא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 39).take 3 = ["יוחנן", "מחילות", "לא"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 13).take 4 = ["בשגגותיהן", "שוין", "לקרקע", "עזרה"]) ∧
    (roofSanctified true l = l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (t : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 40).take 3 = ["מחילות", "לא", "נתקדשו"]) ∧
    (interiorHoly true t = !t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.ChambersRoofsAndTunnels
