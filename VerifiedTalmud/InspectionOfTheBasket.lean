import VerifiedTalmud.Catalog
/-! 3b:19. Assume a later finding and the two alternative readings of the inspection’s effect. With no clean check, both permit applying the finding to the earlier produce. Compare treating an inspection as protection with entertaining a fall immediately after the inspector withdrew his hand. Their evaluations differ exactly for a previously examined basket. -/
namespace Talmud.InspectionOfTheBasket
open Catalog

def words : List String := ["ואי", "בעית", "אימא", "כי", "מודו", "שמאי", "והלל", "בקופה", "שאינה", "בדוקה"]
def context3bp13 : List String := ["(שולי\"ם", "בדוקי\"ן", "מכוסי\"ן", "בזוי\"ת", "סימ\"ן)", "איתמר", "קופה", "שנשתמשו", "בה", "טהרות", "בזוית", "זו", "ונמצא", "שרץ", "בזוית", "אחרת", "חזקיה", "אמר", "טהרות", "הראשונות", "טהורות", "רבי", "יוחנן", "אמר", "טהרות", "הראשונות", "טמאות", "והא", "(בית)", "שמאי", "והלל", "מודו", "בקופה", "דטהרות", "הראשונות", "טמאות"]
def context4ap1 : List String := ["כי", "פליגי", "חזקיה", "ור'", "יוחנן", "בקופה", "בדוקה", "מר", "סבר", "הא", "בדקה", "ומר", "סבר", "אימור", "עם", "סילוק", "ידו", "נפל"]


def retrospective (inspected immediateFall : Bool) := !inspected || immediateFall

def inPassage (p : Person) : Bool :=
  if p = «shammai» then decide ((words.drop 5).take 1 = ["שמאי"]) else
  if p = «hillel» then decide ((words.drop 6).take 1 = ["והלל"]) else
  if p = «hizkiyah-b-hiyya» then decide ((context3bp13.drop 16).take 2 = ["חזקיה", "אמר"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context3bp13.drop 21).take 3 = ["רבי", "יוחנן", "אמר"]) else
  false

theorem agreement (f : Bool) :
    (inPassage «shammai» = true ∧
     inPassage «hillel» = true ∧
     (words.drop 3).take 7 = ["כי", "מודו", "שמאי", "והלל", "בקופה", "שאינה", "בדוקה"]) ∧
    (retrospective false f = true ∧ retrospective false (!f) = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem timing (i : Bool) :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (context4ap1.drop 9).take 9 = ["הא", "בדקה", "ומר", "סבר", "אימור", "עם", "סילוק", "ידו", "נפל"] ∧
     (words.drop 0).take 3 = ["ואי", "בעית", "אימא"] ∧
     (words.drop 7).take 3 = ["בקופה", "שאינה", "בדוקה"]) ∧
    (retrospective i true ≠ retrospective i false ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.InspectionOfTheBasket
