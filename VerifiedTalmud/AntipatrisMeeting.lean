import VerifiedTalmud.Catalog
/-! 69a:10–11. The honor paid to Shimon in the narrative. The phrase “this Jew” describes him. -/
namespace Talmud.AntipatrisMeeting
open Catalog

def report : List String := ["יום", "שבקשו", "כותיים", "את", "בית", "אלהינו", "מאלכסנדרוס", "מוקדון", "להחריבו", "ונתנו", "להם", "באו", "והודיעו", "את", "שמעון", "הצדיק"]
def meeting : List String := ["כיון", "שעלה", "עמוד", "השחר", "אמר", "להם", "מי", "הללו", "אמרו", "לו", "יהודים", "שמרדו", "בך", "כיון", "שהגיע", "לאנטיפטרס", "זרחה", "חמה", "ופגעו", "זה", "בזה", "כיון", "שראה", "לשמעון", "הצדיק", "ירד", "ממרכבתו", "והשתחוה", "לפניו", "אמרו", "לו", "מלך", "גדול", "כמותך", "ישתחוה", "ליהודי", "זה"]

def mention (p : Person) := if p = «alexander» then (report.drop 6).take 2 else
  if p = «shimon-hatzaddik» then report.drop 14 else []
def action (king priest : Person) :=
  if king = «alexander» ∧ priest = «shimon-hatzaddik» then (meeting.drop 25).take 4 else []
theorem recognition : mention «alexander» = ["מאלכסנדרוס","מוקדון"] ∧
    mention «shimon-hatzaddik» = ["שמעון","הצדיק"] ∧ (meeting.drop 23).take 2 = ["לשמעון","הצדיק"] := by decide
theorem sequence : action «alexander» «shimon-hatzaddik» = ["ירד","ממרכבתו","והשתחוה","לפניו"] ∧
    (meeting.drop 34).take 3 = ["ישתחוה","ליהודי","זה"] := by decide

end Talmud.AntipatrisMeeting
