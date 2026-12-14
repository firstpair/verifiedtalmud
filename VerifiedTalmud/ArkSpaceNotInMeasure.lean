import VerifiedTalmud.Catalog
/-! 99a:1–2. The first input records whether the place of the Ark and cherubs is counted in the measure of the chamber; ten cubits stands for any width. Ten cubits on each side fill the twenty-cubit chamber, so the Ark itself adds nothing. The tradition is attributed to Rabbi Levi or, in another version, to Rabbi Yoḥanan. -/
namespace Talmud.ArkSpaceNotInMeasure
open Catalog

def paragraph1 : List String := ["הא", "קא", "משמע", "לן", "למטה", "כלמעלה", "מה", "למעלה", "אין", "משמש", "כלום", "אף", "למטה", "אין", "משמש", "כלום"]
def paragraph2 : List String := ["מסייע", "ליה", "לר'", "לוי", "דאמר", "ר'", "לוי", "ואיתימא", "רבי", "יוחנן", "דבר", "זה", "מסורת", "בידינו", "מאבותינו", "מקום", "ארון", "וכרובים", "אינו", "מן", "המדה", "תניא", "נמי", "הכי", "ארון", "שעשה", "משה", "יש", "לו", "ריוח", "עשר", "אמות", "לכל", "רוח", "ורוח"]

def words : List String := paragraph1 ++ paragraph2
abbrev occupies (countedInMeasure : Bool) (cubits : Nat) : Nat := if countedInMeasure then cubits else 0

def inPassage (p : Person) : Bool :=
  if p = «rabbi-levi» then decide ((words.drop 22).take 2 = ["לוי", "ואיתימא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 24).take 2 = ["רבי", "יוחנן"]) else
  if p = «moses» then decide ((words.drop 42).take 1 = ["משה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-levi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «moses» = true ∧
     (words.drop 8).take 3 = ["אין", "משמש", "כלום"]) ∧
    (occupies false 10 = 0 ∧ occupies true 10 = 10) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (side : Nat) :
    (inPassage «rabbi-levi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «moses» = true ∧
     (words.drop 45).take 6 = ["ריוח", "עשר", "אמות", "לכל", "רוח", "ורוח"]) ∧
    (side = 10 → 2 * side = 20) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ArkSpaceNotInMeasure
