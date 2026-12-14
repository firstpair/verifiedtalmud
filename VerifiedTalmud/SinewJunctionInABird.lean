import VerifiedTalmud.Catalog
/-! 57a:8. When the legs were cut below the joint and the junction of the sinews was not removed. Rabbi Abba objected from Rav Huna’s report that Rav declares a bird with a dislocated thigh kosher. Rav Yirmeya answered that Rav applied the Mishnah to a bird as well. -/
namespace Talmud.SinewJunctionInABird
open Catalog

def words : List String := ["אזל", "רבי", "אבא", "אשכחיה", "לרב", "ירמיה", "בר", "אבא", "דקא", "בדיק", "בצומת", "הגידין", "אמר", "ליה", "למה", "ליה", "למר", "כולי", "האי", "והא", "רב", "הונא", "אמר", "רב", "שמוטת", "ירך", "בעוף", "כשרה", "אמר", "ליה", "אנא", "מתניתין", "ידענא", "בהמה", "שנחתכו", "רגליה", "מן", "הארכובה", "ולמטה", "כשרה", "מן", "הארכובה", "ולמעלה", "פסולה", "וכן", "שניטל", "צומת", "הגידין", "ואמר", "רב", "עלה", "וכן", "בעוף"]

abbrev kosher (cutAboveJoint sinewsRemoved : Bool) := !cutAboveJoint && !sinewsRemoved
abbrev mustInspect (isBird ravExtendsToBird : Bool) := !isBird || ravExtendsToBird

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abba» then decide ((words.drop 0).take 3 = ["אזל", "רבי", "אבא"]) else
  if p = «rav-yirmeyah-b-abba» then decide ((words.drop 4).take 4 = ["לרב", "ירמיה", "בר", "אבא"]) else
  if p = «rav-huna» then decide ((words.drop 19).take 3 = ["והא", "רב", "הונא"]) else
  if p = «rav» then decide ((words.drop 48).take 3 = ["ואמר", "רב", "עלה"]) else
  false

theorem textualCase (a s : Bool) :
    (inPassage «rabbi-abba» = true ∧
     inPassage «rav-yirmeyah-b-abba» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav» = true ∧
     (words.drop 36).take 12 = ["מן", "הארכובה", "ולמטה", "כשרה", "מן", "הארכובה", "ולמעלה", "פסולה", "וכן", "שניטל", "צומת", "הגידין"]) ∧
    (kosher a s = true ↔ a = false ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases s <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-abba» = true ∧
     inPassage «rav-yirmeyah-b-abba» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav» = true ∧
     (words.drop 14).take 5 = ["למה", "ליה", "למר", "כולי", "האי"] ∧
     (words.drop 48).take 5 = ["ואמר", "רב", "עלה", "וכן", "בעוף"]) ∧
    (mustInspect true r = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.SinewJunctionInABird
