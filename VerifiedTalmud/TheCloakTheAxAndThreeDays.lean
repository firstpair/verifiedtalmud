import VerifiedTalmud.Catalog
/-! 30b:20. Read the baraita onto the following side. The road setting is already sufficient on the first observation, whereas the protected location does not by itself establish loss. Use the same consecutive-day rule as in the next line. In Rav Yehuda’s report of Rav the preceding explanation allows the first three days of unusual grazing. The baraita calls the listed fence-side finds lost after three consecutive observations. Compare the literal thresholds in their separate settings. -/
namespace Talmud.TheCloakTheAxAndThreeDays
open Catalog

def words : List String := ["תניא", "נמי", "הכי", "מצא", "טלית", "וקרדום"]
def context30bp18 : List String := ["ולעולם", "אמר", "רב", "יהודה", "אמר", "רב", "עד", "שלשה", "ימים", "היכי", "דמי", "אי", "בלילותא", "אפי'", "חדא", "שעתא", "נמי", "אי", "ביממא", "אפי'", "טובא", "נמי", "לא"]
def context31ap1 : List String := ["באסרטיא", "ופרה", "רצה", "בין", "הכרמים", "הרי", "זו", "אבידה", "טלית", "בצד", "גדר", "קרדום", "בצד", "גדר", "ופרה", "רועה", "בין", "הכרמים", "אין", "זו", "אבידה", "ג'", "ימים", "זה", "אחר", "זה", "הרי", "זו", "אבידה", "ראה", "מים", "ששוטפין", "ובאין", "הרי", "זה", "גודר", "בפניהם"]
def context30bp19 : List String := ["לא", "צריכא", "דהוה", "חזי", "לה", "בקדמתא", "ובחשכתא", "תלתא", "יומי", "אמרינן", "איתרמויי", "אתרמי", "לה", "ונפקא", "טפי", "ודאי", "אבידה", "היא"]


def objects (onRoad : Bool) (days : Nat) := onRoad = true ∨ 3 ≤ days
def unusualGrazing (days : Nat) := 3 < days

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((context30bp18.drop 1).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «rav» then decide ((context30bp18.drop 4).take 5 = ["אמר", "רב", "עד", "שלשה", "ימים"]) else
  false

theorem position (days : Nat) :
    ((context31ap1.drop 0).take 8 = ["באסרטיא", "ופרה", "רצה", "בין", "הכרמים", "הרי", "זו", "אבידה"] ∧
     (context31ap1.drop 8).take 6 = ["טלית", "בצד", "גדר", "קרדום", "בצד", "גדר"] ∧
     (words.drop 0).take 6 = ["תניא", "נמי", "הכי", "מצא", "טלית", "וקרדום"]) ∧
    ((objects true days ∧ ¬ objects false days) ↔ days < 3) := by
  refine ⟨by decide, ?_⟩
  simp [objects]

theorem thresholds (days : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (context31ap1.drop 21).take 8 = ["ג'", "ימים", "זה", "אחר", "זה", "הרי", "זו", "אבידה"] ∧
     (context30bp19.drop 7).take 11 = ["תלתא", "יומי", "אמרינן", "איתרמויי", "אתרמי", "לה", "ונפקא", "טפי", "ודאי", "אבידה", "היא"] ∧
     (words.drop 3).take 3 = ["מצא", "טלית", "וקרדום"]) ∧
    ((objects false days ∧ ¬ unusualGrazing days) ↔ days = 3) := by
  refine ⟨by decide, ?_⟩
  simp [objects, unusualGrazing] <;> omega

end Talmud.TheCloakTheAxAndThreeDays
