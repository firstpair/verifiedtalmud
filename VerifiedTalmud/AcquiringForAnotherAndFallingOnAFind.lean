import VerifiedTalmud.Catalog
/-! 10a:12–13. Fix lifting and distinguish the request to acquire from the request to hand over. Treat falling alone as no prior acquisition in this Mishnah. Compare with effective acquisition on another’s behalf. -/
namespace Talmud.AcquiringForAnotherAndFallingOnAFind
open Catalog

def paragraph12 : List String := ["אמר", "ר'", "חייא", "בר", "אבא", "אמר", "ר'", "יוחנן", "המגביה", "מציאה", "לחבירו", "קנה", "חבירו", "ואם", "תאמר", "משנתינו", "דאמר", "תנה", "לי", "ולא", "אמר", "זכה", "לי:"]
def paragraph13 : List String := ["מתני׳", "ראה", "את", "המציאה", "ונפל", "עליה", "ובא", "אחר", "והחזיק", "בה", "זה", "שהחזיק", "בה", "זכה", "בה:"]

def words : List String := paragraph12 ++ paragraph13
abbrev beneficiary (lift acquireFor : Bool) := lift && acquireFor
abbrev laterWins (priorAcquired seized : Bool) := !priorAcquired && seized

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 1).take 4 = ["ר'", "חייא", "בר", "אבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 6).take 2 = ["ר'", "יוחנן"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 13 = ["אמר", "ר'", "חייא", "בר", "אבא", "אמר", "ר'", "יוחנן", "המגביה", "מציאה", "לחבירו", "קנה", "חבירו"] ∧
     (words.drop 16).take 7 = ["דאמר", "תנה", "לי", "ולא", "אמר", "זכה", "לי:"]) ∧
    (beneficiary true a = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 24).take 5 = ["ראה", "את", "המציאה", "ונפל", "עליה"] ∧
     (words.drop 33).take 5 = ["זה", "שהחזיק", "בה", "זכה", "בה:"]) ∧
    (laterWins false s = s ∧ laterWins (beneficiary true true) s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.AcquiringForAnotherAndFallingOnAFind
