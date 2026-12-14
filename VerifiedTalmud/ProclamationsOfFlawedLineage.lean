import VerifiedTalmud.Catalog
/-! 70b:9–10. Of the two lines, the dove’s house is pure and the raven’s house is flawed, by the mnemonic Rav Yehuda cites. Rav Yehuda names four individuals: Adda, Yonatan, Yehuda bar Pappa and Bati bar Toviya. Rava names five families. The four individuals have no catalog entries. -/
namespace Talmud.ProclamationsOfFlawedLineage
open Catalog

def paragraph9 : List String := ["ההוא", "יומא", "אקרען", "כמה", "כתובתא", "בנהרדעא", "כי", "קא", "נפיק", "נפקי", "אבתריה", "למירגמיה", "אמר", "להו", "אי", "שתיקו", "שתיקו", "ואי", "לא", "מגלינא", "עלייכו", "הא", "דאמר", "שמואל", "תרתי", "זרעייתא", "איכא", "בנהרדעא", "חדא", "מיקריא", "דבי", "יונה", "וחדא", "מיקריא", "דבי", "עורבתי", "וסימניך", "טמא", "טמא", "טהור", "טהור", "שדיוה", "לההוא", "ריגמא", "מידייהו", "וקם", "אטמא", "בנהר", "מלכא"]
def paragraph10 : List String := ["מכריז", "רב", "יהודה", "בפומבדיתא", "אדא", "ויונתן", "עבדי", "יהודה", "בר", "פפא", "ממזירא", "בטי", "בר", "טוביה", "ברמות", "רוחא", "לא", "שקיל", "גיטא", "דחירותא", "מכריז", "רבא", "במחוזא", "בלאי", "דנאי", "טלאי", "מלאי", "זגאי", "כולם", "לפסול", "אמר", "רב", "יהודה", "גובאי", "גבעונאי", "דורנוניתא", "דראי", "נתינאי", "אמר", "רב", "יוסף", "האי", "בי", "כובי", "דפומבדיתא", "כולם", "דעבדי"]

def words : List String := paragraph9 ++ paragraph10
abbrev unflawedLines (lines flawed : Nat) : Nat := lines - flawed
abbrev proclaimed (individuals families : Nat) : Nat := individuals + families

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 22).take 3 = ["דאמר", "שמואל", "תרתי"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 49).take 3 = ["מכריז", "רב", "יהודה"]) else
  if p = «rava» then decide ((words.drop 69).take 3 = ["מכריז", "רבא", "במחוזא"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 87).take 4 = ["אמר", "רב", "יוסף", "האי"]) else
  false

theorem textualCase (l f : Nat) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 24).take 4 = ["תרתי", "זרעייתא", "איכא", "בנהרדעא"]) ∧
    (l = 2 → f = 1 → unflawedLines l f = 1) := by
  refine ⟨by decide, ?_⟩
  unfold unflawedLines
  omega

theorem consequence (i f : Nat) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 72).take 7 = ["בלאי", "דנאי", "טלאי", "מלאי", "זגאי", "כולם", "לפסול"]) ∧
    (i = 4 → f = 5 → proclaimed i f = 9) := by
  refine ⟨by decide, ?_⟩
  unfold proclaimed
  omega

end Talmud.ProclamationsOfFlawedLineage
