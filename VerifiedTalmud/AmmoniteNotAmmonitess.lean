import VerifiedTalmud.Catalog
/-! 77b:8–10. The flags mark Ammonite lineage and male sex. “An Ammonite”, not an Ammonitess: the male is barred and the female is fit. The flags mark that the father is an Ammonite and that the child is a son. In the baraita Rav Shmuel bar Yehuda reported, her son from an Ammonite is unfit and her daughter fit. -/
namespace Talmud.AmmoniteNotAmmonitess
open Catalog

def paragraph8 : List String := ["אמר", "רב", "יוסף", "היינו", "דשמענא", "ליה", "לרב", "יהודה", "דאמר", "עמיו", "מעמיו", "ולא", "ידענא", "מאי", "קאמר"]
def paragraph9 : List String := ["כי", "אתא", "רב", "שמואל", "בר", "יהודה", "אמר", "הכי", "תנא", "קמיה", "אשה", "עמונית", "כשרה", "בנה", "מעמוני", "פסול", "ובתה", "מעמוני", "כשרה", "במה", "דברים", "אמורים", "בעמוני", "ועמונית", "שנתגיירו", "אבל", "בתה", "מעמוני", "פסולה"]
def paragraph10 : List String := ["אמר", "ליה", "פוק", "תני", "לברא", "מאי", "דאמרת", "אשה", "עמונית", "כשרה", "עמוני", "ולא", "עמונית", "בנה", "מעמוני", "פסול", "דהא", "עמוני", "הוא"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev barred (ammoniteLineage male : Bool) : Bool := ammoniteLineage && male
abbrev childFit (fatherAmmonite son : Bool) : Bool := !(fatherAmmonite && son)

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 0).take 4 = ["אמר", "רב", "יוסף", "היינו"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 6).take 3 = ["לרב", "יהודה", "דאמר"]) else
  if p = «rav-shmuel-b-yehudah» then decide ((words.drop 17).take 4 = ["רב", "שמואל", "בר", "יהודה"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-shmuel-b-yehudah» = true ∧
     (words.drop 54).take 3 = ["עמוני", "ולא", "עמונית"]) ∧
    (barred true true = true ∧ barred true false = false ∧ barred false m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-shmuel-b-yehudah» = true ∧
     (words.drop 28).take 6 = ["בנה", "מעמוני", "פסול", "ובתה", "מעמוני", "כשרה"]) ∧
    (childFit true true = false ∧ childFit true false = true ∧ childFit false s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.AmmoniteNotAmmonitess
