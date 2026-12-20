import VerifiedTalmud.Catalog
/-! 15b:9. Rabbi Yoḥanan reports Reish Lakish’s comparison by origin. Compare extending it to the outer surface with the proposed exception for repairability. Represent susceptibility on the outside and return of the old impurity as two coordinates. For glass, repaired vessels can contract impurity prospectively, yet the old status does not return. -/
namespace Talmud.GlassBetweenTwoAnalogies
open Catalog

def words : List String := ["אלא", "מעתה"]
def context15bp7 : List String := ["כלי", "זכוכית", "מ\"ט", "גזור", "בהו", "רבנן", "טומאה", "א\"ר", "יוחנן", "אמר", "ר\"ל", "הואיל", "ותחלת", "ברייתן", "מן", "החול", "שוינהו", "רבנן", "ככלי", "חרס", "אלא", "מעתה", "לא", "תהא", "להן", "טהרה", "במקוה", "אלמה", "תנן", "ואלו", "חוצצין", "בכלים", "הזפת", "והמור", "בכלי", "זכוכית"]
def context16ap1 : List String := ["לא", "ליטמו", "מגבן", "אלמה", "תנן.", "כלי", "חרס", "וכלי", "נתר", "טומאתן", "שוה", "מיטמאין", "ומטמאין", "מאויריהן", "ומיטמאין", "מאחוריהן", "ואין", "מיטמאין", "מגביהן", "ושבירתן", "מטהרתן", "כלי", "נתר", "וכלי", "חרס", "הוא", "דטומאתן", "שוה", "אבל", "מידי", "אחרינא", "לא", "אמרי", "כיון.", "דכי", "נשתברו", "יש", "להם", "תקנה", "שוינהו", "ככלי", "מתכות"]
def context16ap2 : List String := ["אלא", "מעתה", "יחזרו", "לטומאתן", "ישנה", "ככלי", "מתכות", "דתנן", "כלי", "מתכות", "פשוטיהן", "ומקבליהן", "טמאין", "נשברו", "טהרו", "חזר", "ועשה", "מהן", "כלים", "חזרו", "לטומאתן", "ישנה", "ואילו", "גבי", "כלי", "זכוכית", "תנן", "כלי", "עץ", "וכלי", "עור", "וכלי", "עצם", "וכלי", "זכוכית", "פשוטיהן", "טהורין", "ומקבליהן", "טמאין", "נשברו", "טהרו", "חזר", "ועשה", "מהן", "כלים", "מקבלין", "טומאה", "מכאן", "ולהבא", "מכאן", "ולהבא", "אין", "למפרע", "לא"]


def outer (earthenOrigin repairable : Bool) := !earthenOrigin || repairable

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((context15bp7.drop 7).take 2 = ["א\"ר", "יוחנן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((context15bp7.drop 9).take 2 = ["אמר", "ר\"ל"]) else
  false

theorem prediction (sand mend : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (context15bp7.drop 11).take 9 = ["הואיל", "ותחלת", "ברייתן", "מן", "החול", "שוינהו", "רבנן", "ככלי", "חרס"] ∧
     (context16ap1.drop 0).take 3 = ["לא", "ליטמו", "מגבן"] ∧
     (words.drop 0).take 2 = ["אלא", "מעתה"]) ∧
    (outer sand mend ≠ !sand ↔ sand = true ∧ mend = true) := by
  refine ⟨by decide, ?_⟩
  cases sand <;> cases mend <;> decide

theorem differentAxes (metalReturn : Bool) :
    ((context16ap1.drop 34).take 8 = ["דכי", "נשתברו", "יש", "להם", "תקנה", "שוינהו", "ככלי", "מתכות"] ∧
     (context16ap2.drop 49).take 5 = ["מכאן", "ולהבא", "אין", "למפרע", "לא"] ∧
     (words.drop 0).take 2 = ["אלא", "מעתה"]) ∧
    ((outer true true, false) = (true, metalReturn) ↔ metalReturn = false) := by
  refine ⟨by decide, ?_⟩
  cases metalReturn <;> decide

end Talmud.GlassBetweenTwoAnalogies
