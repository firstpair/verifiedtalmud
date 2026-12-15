import VerifiedTalmud.Catalog
/-! 50a:1–2. Rabbi Yose, lest they say Meir lies down and Yehuda is angry, argues: if the nazirite shaves for a limb of the corpse, then all the more for the whole of it. The flags mark the whole corpse and a limb of it. View 1 is Rabbi Yoḥanan’s explanation: the mishna is needed only for a miscarried fetus whose limbs were not yet joined by sinews; the flag marks joined limbs. -/
namespace Talmud.MeirLiesDownYehudaAngry
open Catalog

def paragraph1 : List String := ["אמר", "ר'", "יוסי", "יאמרו", "מאיר", "שכב", "יהודה", "כעס", "יוסי", "שתק", "תורה", "מה", "תהא", "עליה", "א\"ר", "יוסי", "לא", "נצרכה", "אלא", "למת", "שאין", "עליו", "כזית", "בשר", "ועדיין", "יאמר", "על", "אבר", "ממנו", "מגלח", "על", "כולו", "לא", "כל", "שכן"]
def paragraph2 : List String := ["אלא", "כדאמר", "רבי", "יוחנן", "לא", "נצרכה", "אלא", "לנפל", "שלא", "נתקשרו", "אבריו", "בגידין", "הכא", "נמי", "בנפל", "שלא", "נתקשרו", "אבריו", "בגידין"]

def words : List String := paragraph1 ++ paragraph2
abbrev shaves (wholeCorpse limb : Bool) : Bool := wholeCorpse || limb
abbrev caseFits (view : Nat) (joined : Bool) : Bool := decide (view = 1) && !joined

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 0).take 3 = ["אמר", "ר'", "יוסי"]) else
  if p = «rabbi-meir» then decide ((words.drop 3).take 2 = ["יאמרו", "מאיר"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 6).take 2 = ["יהודה", "כעס"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 36).take 3 = ["כדאמר", "רבי", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 26).take 9 = ["על", "אבר", "ממנו", "מגלח", "על", "כולו", "לא", "כל", "שכן"]) ∧
    (shaves true false = true ∧ shaves false true = true ∧ shaves false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 42).take 5 = ["לנפל", "שלא", "נתקשרו", "אבריו", "בגידין"]) ∧
    (caseFits 1 false = true ∧ caseFits 1 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MeirLiesDownYehudaAngry
