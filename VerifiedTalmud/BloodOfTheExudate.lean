import VerifiedTalmud.Catalog
/-! 20b:7–8. The mishna lists four kinds that make one liable (slaughter, piercing, uprooting, bloodletting through which life departs) and five that do not (spleen, heart, eggs, grasshoppers, exudate). Rabbi Yehuda makes the exudate liable, moving one kind from the exempt list to the liable list; the nine kinds stay nine. -/
namespace Talmud.BloodOfTheExudate
open Catalog

def paragraph7 : List String := ["מתני׳", "אכל", "דם", "שחיטה", "בבהמה", "בחיה", "ובעוף", "בין", "טמאין", "בין", "טהורין", "דם", "נחירה", "דם", "עיקור", "דם", "הקזה", "שהנשמה", "יוצאה", "בו", "חייבין", "עליו"]
def paragraph8 : List String := ["דם", "הטחול", "דם", "הלב", "דם", "ביצים", "דם", "חגבים", "דם", "התמצית", "אין", "חייבין", "עליו", "רבי", "יהודה", "מחייב", "בדם", "התמצית:"]

def words : List String := paragraph7 ++ paragraph8
abbrev liableKinds (yehuda : Bool) : Nat := if yehuda then 5 else 4
abbrev exemptKinds (yehuda : Bool) : Nat := if yehuda then 4 else 5

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 35).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 11).take 11 = ["דם", "נחירה", "דם", "עיקור", "דם", "הקזה", "שהנשמה", "יוצאה", "בו", "חייבין", "עליו"]) ∧
    (liableKinds false = 4 ∧ exemptKinds false = 5) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 35).take 4 = ["רבי", "יהודה", "מחייב", "בדם"]) ∧
    (liableKinds true = liableKinds false + 1 ∧ liableKinds b + exemptKinds b = 9) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.BloodOfTheExudate
