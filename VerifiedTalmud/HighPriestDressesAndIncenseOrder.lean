import VerifiedTalmud.Catalog
/-! 31b:3–4. The flags mark that he has put on the golden garments and that he sanctified his hands and feet. Then they bring him the daily offering. The flag marks the morning. The morning incense comes between the blood and the limbs; the afternoon incense between the limbs and the libations. No catalog person is named in these paragraphs. -/
namespace Talmud.HighPriestDressesAndIncenseOrder
open Catalog

def paragraph3 : List String := ["מתני׳", "פשט", "ירד", "וטבל", "עלה", "ונסתפג", "הביאו", "לו", "בגדי", "זהב", "ולבש", "וקידש", "ידיו", "ורגליו", "הביאו", "לו", "את", "התמיד", "קרצו", "ומירק", "אחר", "שחיטה", "על", "ידו", "קבל", "את", "הדם", "וזרקו"]
def paragraph4 : List String := ["נכנס", "להקטיר", "קטורת", "של", "שחר", "ולהיטיב", "את", "הנרות", "ולהקריב", "את", "הראש", "ואת", "האברים", "והחביתין", "ואת", "היין", "קטורת", "של", "שחר", "היתה", "קריבה", "בין", "דם", "לאברים", "של", "בין", "הערבים", "בין", "איברים", "לנסכים"]

def words : List String := paragraph3 ++ paragraph4
abbrev readyForTamid (dressedGold sanctified : Bool) : Bool := dressedGold && sanctified
abbrev incenseAfter (morning : Bool) : String := if morning then "blood" else "limbs"
abbrev incenseBefore (morning : Bool) : String := if morning then "limbs" else "libations"

theorem textualCase (d s : Bool) :
    ((words.drop 6).take 8 = ["הביאו", "לו", "בגדי", "זהב", "ולבש", "וקידש", "ידיו", "ורגליו"]) ∧
    (readyForTamid d s = true ↔ d = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases s <;> decide

theorem consequence (m : Bool) :
    ((words.drop 44).take 8 = ["קטורת", "של", "שחר", "היתה", "קריבה", "בין", "דם", "לאברים"]) ∧
    ((incenseAfter m = "blood" ↔ m = true) ∧ (incenseBefore m = "libations" ↔ m = false)) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.HighPriestDressesAndIncenseOrder
