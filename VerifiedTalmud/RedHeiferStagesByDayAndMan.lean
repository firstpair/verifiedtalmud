import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 42b:3–4. The flags mark that the sprinkler is a man and that it is done by day. Both are required. He cites it in support of Rav. Included: slaughter, receiving the blood, sprinkling the blood, burning, and casting the cedar, hyssop and crimson (counted as one stage). Excluded: gathering the ashes, filling the water, sanctification. -/
namespace Talmud.RedHeiferStagesByDayAndMan
open Catalog

def paragraph3 : List String := ["מתיב", "ר'", "יהושע", "בר", "אבא", "לסיועיה", "לרב", "אין", "לי", "אלא", "הזאת", "מימיה", "שאין", "כשרין", "באשה", "כבאיש", "ואין", "כשרין", "אלא", "ביום"]
def paragraph4 : List String := ["מניין", "לרבות", "שחיטתה", "וקבלת", "דמה", "והזאת", "דמה", "ושריפתה", "והשלכת", "עץ", "ארז", "ואזוב", "ושני", "תולעת", "ת\"ל", "תורה", "יכול", "שאני", "מרבה", "אף", "אסיפת", "אפרה", "ומילוי", "מים", "וקידוש", "ת\"ל", "זאת"]

def words : List String := paragraph3 ++ paragraph4
abbrev validSprinkling (byMan byDay : Bool) : Bool := byMan && byDay
abbrev stages (included excluded : Nat) : Nat := included + excluded

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-abba» then decide ((words.drop 2).take 3 = ["יהושע", "בר", "אבא"]) else
  if p = «rav» then decide ((words.drop 6).take 1 = ["לרב"]) else
  false

theorem textualCase (m d : Bool) :
    (inPassage «rabbi-yehoshua-b-abba» = true ∧
     inPassage «rav» = true ∧
     (words.drop 12).take 8 = ["שאין", "כשרין", "באשה", "כבאיש", "ואין", "כשרין", "אלא", "ביום"]) ∧
    (validSprinkling m d = true ↔ m = true ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases d <;> decide

theorem consequence (i e : Nat) :
    (inPassage «rabbi-yehoshua-b-abba» = true ∧
     inPassage «rav» = true ∧
     (words.drop 36).take 9 = ["יכול", "שאני", "מרבה", "אף", "אסיפת", "אפרה", "ומילוי", "מים", "וקידוש"]) ∧
    (i = 5 → e = 3 → stages i e = 8) := by
  refine ⟨by decide, ?_⟩
  unfold stages
  omega

end Talmud.RedHeiferStagesByDayAndMan
