import VerifiedTalmud.Catalog
/-! 47b:14–15. A true flag follows the ruling Rav Ḥiyya bar Avin reports from Rabbi Yoḥanan, a false flag the one Rav Yehuda reports from Shmuel. The objection applies the rule that the law follows Rabbi Yoḥanan against Shmuel. -/
namespace Talmud.GentileObjectsSabbathBase
open Catalog

def paragraph14 : List String := ["א\"ל", "רבינא", "לרבא", "מאי", "דעתיך", "דאמר", "רב", "יהודה", "אמר", "שמואל", "חפצי", "נכרי", "אין", "קונין", "שביתה"]
def paragraph15 : List String := ["והא", "שמואל", "ור'", "יוחנן", "הלכה", "כר'", "יוחנן", "ואמר", "רב", "חייא", "בר", "אבין", "אמר", "ר'", "יוחנן", "חפצי", "נכרי", "קונין", "שביתה", "גזירה", "בעלים", "דנכרי", "אטו", "בעלים", "דישראל"]

def words : List String := paragraph14 ++ paragraph15
abbrev acquires (followYohanan : Bool) := followYohanan

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 2).take 1 = ["לרבא"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 6).take 2 = ["רב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 9).take 1 = ["שמואל"]) else
  if p = «rav-hiyya-b-avin» then decide ((words.drop 24).take 3 = ["חייא", "בר", "אבין"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 18).take 1 = ["יוחנן"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-hiyya-b-avin» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 10).take 5 = ["חפצי", "נכרי", "אין", "קונין", "שביתה"] ∧
     (words.drop 30).take 4 = ["חפצי", "נכרי", "קונין", "שביתה"]) ∧
    (acquires a ≠ acquires b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-hiyya-b-avin» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 15).take 7 = ["והא", "שמואל", "ור'", "יוחנן", "הלכה", "כר'", "יוחנן"]) ∧
    (acquires true = true ∧ acquires false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GentileObjectsSabbathBase
