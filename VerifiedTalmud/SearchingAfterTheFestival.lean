import VerifiedTalmud.Catalog
/-! 10b:13–14. Stages are numbered: the evening of the fourteenth, its morning, the time of removal (for the Rabbis, the festival), and after the festival. Rabbi Yehuda stops at the time of removal. The Rabbis let one who did not search do so during the festival and even after it. -/
namespace Talmud.SearchingAfterTheFestival
open Catalog

def paragraph13 : List String := ["מתני׳", "ר'", "יהודה", "אומר", "בודקין", "אור", "י\"ד", "ובי\"ד", "שחרית", "ובשעת", "הביעור", "וחכ\"א", "לא", "בדק", "אור", "י\"ד", "יבדוק", "בי\"ד"]
def paragraph14 : List String := ["לא", "בדק", "בי\"ד", "יבדוק", "בתוך", "המועד", "לא", "בדק", "בתוך", "המועד", "יבדוק", "לאחר", "המועד", "ומה", "שמשייר", "יניחנו", "בצינעא", "כדי", "שלא", "יהא", "צריך", "בדיקה", "אחריו:"]

def words : List String := paragraph13 ++ paragraph14
abbrev maySearch (yehudaView : Bool) (stage : Nat) : Bool := stage ≤ (if yehudaView then 3 else 4)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 1).take 2 = ["ר'", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 8).take 3 = ["שחרית", "ובשעת", "הביעור"]) ∧
    (maySearch true 3 = true ∧ maySearch true 4 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 28).take 3 = ["יבדוק", "לאחר", "המועד"]) ∧
    (maySearch false 4 = true ∧ maySearch false 5 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SearchingAfterTheFestival
