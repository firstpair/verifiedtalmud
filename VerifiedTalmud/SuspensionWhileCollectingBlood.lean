import VerifiedTalmud.Catalog
/-! 26a:16–17. In the initial dialogue Shmuel’s father requires ordinary posture for collection as service. With just the person suspended, his correction allows slaughter and rejects collection. The father limits the location requirement here to slaughter. Compare all four replies to Shmuel. This is the exchange before Abaye distinguishes grades of sanctity at 26a:18. -/
namespace Talmud.SuspensionWhileCollectingBlood
open Catalog

def paragraph16 : List String := ["נתלה", "וקבל", "מהו", "אמר", "ליה", "כשרה", "אמר", "ליה", "אישתבשת", "אין", "דרך", "שירות", "בכך"]
def paragraph17 : List String := ["תלה", "וקיבל", "מהו", "אמר", "ליה", "פסולה", "אמר", "ליה", "אישתבשת", "שחיטה", "על", "ירך", "ולא", "קבלה", "על", "ירך"]

def words : List String := paragraph16 ++ paragraph17
def context26ap12 : List String := ["בעא", "מיניה", "אבוה", "דשמואל", "משמואל", "היא", "בפנים", "ורגליה", "בחוץ", "מהו"]
def context26ap14 : List String := ["תלה", "ושחט", "מהו", "א\"ל", "כשרה", "א\"ל", "אישתבשת", "בעינן", "שחיטה", "על", "ירך", "וליכא"]
def context26ap15 : List String := ["נתלה", "ושחט", "מהו", "אמר", "ליה", "פסולה", "אמר", "ליה", "אישתבשת", "שחיטה", "על", "ירך", "ולא", "שוחט", "על", "ירך"]
def corrected (collecting personSuspended : Bool) := collecting != personSuspended
def initial (collecting personSuspended : Bool) := collecting == personSuspended
def inPassage (p : Person) : Bool :=
  if p = «avuha-di-shmuel» then decide ((context26ap12.drop 2).take 2 = ["אבוה", "דשמואל"]) else
  if p = «shmuel-(amora)» then decide ((context26ap12.drop 4).take 1 = ["משמואל"]) else
  false

theorem textualCase (stage : Bool) :
    (inPassage «avuha-di-shmuel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 6 = ["נתלה", "וקבל", "מהו", "אמר", "ליה", "כשרה"] ∧
     (words.drop 8).take 5 = ["אישתבשת", "אין", "דרך", "שירות", "בכך"]) ∧
    (((context26ap14.drop 0).take 3 = ["תלה", "ושחט", "מהו"] ∧ (context26ap15.drop 9).take 7 = ["שחיטה", "על", "ירך", "ולא", "שוחט", "על", "ירך"]) ∧ (corrected stage true = true ↔ stage = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases stage <;> decide

theorem consequence (stage person : Bool) :
    (inPassage «avuha-di-shmuel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 13).take 6 = ["תלה", "וקיבל", "מהו", "אמר", "ליה", "פסולה"] ∧
     (words.drop 22).take 7 = ["שחיטה", "על", "ירך", "ולא", "קבלה", "על", "ירך"]) ∧
    (((context26ap14.drop 0).take 3 = ["תלה", "ושחט", "מהו"] ∧ (context26ap15.drop 9).take 7 = ["שחיטה", "על", "ירך", "ולא", "שוחט", "על", "ירך"]) ∧ (corrected stage false = stage ∧ corrected stage person ≠ initial stage person)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases stage <;> cases person <;> decide

end Talmud.SuspensionWhileCollectingBlood
