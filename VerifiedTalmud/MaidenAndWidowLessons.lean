import VerifiedTalmud.Catalog
/-! 22a:9–10. One lesson comes from a maiden and one from a widow. Let n and f be the distances to the near synagogue and to Rabbi Yoḥanan’s study hall. The widow claims reward for the extra steps. -/
namespace Talmud.MaidenAndWidowLessons
open Catalog

def paragraph9 : List String := ["איני", "והאמר", "רבי", "יוחנן", "למדנו", "יראת", "חטא", "מבתולה", "וקיבול", "שכר", "מאלמנה", "יראת", "חטא", "מבתולה", "דר'", "יוחנן", "שמעה", "לההיא", "בתולה", "דנפלה", "אאפה", "וקאמרה", "רבש\"ע", "בראת", "גן", "עדן", "ובראת", "גיהנם", "בראת", "צדיקים", "ובראת", "רשעים", "יהי", "רצון", "מלפניך", "שלא", "יכשלו", "בי", "בני", "אדם"]
def paragraph10 : List String := ["קיבול", "שכר", "מאלמנה", "דההיא", "אלמנה", "דהואי", "בי", "כנישתא", "בשיבבותה", "כל", "יומא", "הות", "אתיא", "ומצלה", "בי", "מדרשיה", "דר'", "יוחנן", "אמר", "לה", "בתי", "לא", "בית", "הכנסת", "בשיבבותך", "אמרה", "ליה", "רבי", "ולא", "שכר", "פסיעות", "יש", "לי"]

def words : List String := paragraph9 ++ paragraph10


def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 3).take 1 = ["יוחנן"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 4).take 7 = ["למדנו", "יראת", "חטא", "מבתולה", "וקיבול", "שכר", "מאלמנה"]) ∧
    (a = 1 → b = 1 → a + b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (n f : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 68).take 5 = ["ולא", "שכר", "פסיעות", "יש", "לי"]) ∧
    (n < f → n + (f - n) = f ∧ 0 < f - n) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.MaidenAndWidowLessons
