import VerifiedTalmud.Catalog
/-! 27a:18. Group the glued crack and assembled fragments under the unconditional wording of this Mishnah, without extending the ruling to repairs not described. Compare a sealed puncture in the next clause. Only there does the stated ruling depend on whether the seal impedes sounding the horn. -/
namespace Talmud.GluedHornsAndTheSealedHole
open Catalog

def words : List String := ["מתני׳", "שופר", "שנסדק", "ודבקו", "פסול", "דיבק", "שברי", "שופרות", "פסול"]

def context27bp1 : List String := ["ניקב", "וסתמו", "אם", "מעכב", "את", "התקיעה", "פסול", "ואם", "לאו", "כשר", "התוקע", "לתוך", "הבור", "או", "לתוך", "הדות", "או", "לתוך", "הפיטס", "אם", "קול", "שופר", "שמע", "יצא", "ואם", "קול", "הברה", "שמע", "לא", "יצא"]
inductive Repair where
  | crack | pieces | hole
  deriving DecidableEq
def fits (r : Repair) (impedes : Bool) := r == .hole && !impedes

theorem textualCase (impeded : Bool) :
    ((words.drop 1).take 8 = ["שופר", "שנסדק", "ודבקו", "פסול", "דיבק", "שברי", "שופרות", "פסול"]) ∧
    (fits .crack impeded = fits .pieces impeded ∧ fits .pieces impeded = false) := by
  refine ⟨by decide, ?_⟩
  cases impeded <;> decide

theorem consequence (r : Repair) :
    ((words.drop 1).take 4 = ["שופר", "שנסדק", "ודבקו", "פסול"]) ∧
    (((context27bp1.drop 0).take 10 = ["ניקב", "וסתמו", "אם", "מעכב", "את", "התקיעה", "פסול", "ואם", "לאו", "כשר"]) ∧ (fits r false ≠ fits r true ↔ r = .hole)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.GluedHornsAndTheSealedHole
