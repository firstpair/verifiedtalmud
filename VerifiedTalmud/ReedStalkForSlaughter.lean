import VerifiedTalmud.Catalog
/-! 16b:10–11. The first flag marks a reed stalk, the second the marsh kind that does not splinter. The permitting baraita speaks of that kind; flint and glass are permitted in any case. Rav Pappa cut fish innards, in which a splinter would be seen, and Rabba bar Rav Huna cut fowl, whose flesh is soft. With neither condition the baraita’s prohibition stands. -/
namespace Talmud.ReedStalkForSlaughter
open Catalog

def paragraph10 : List String := ["אין", "שוחטין", "בה", "והתניא", "בכל", "שוחטין", "בין", "בצור", "בין", "בזכוכית", "בין", "בקרומית", "של", "קנה", "אמר", "רב", "פפא", "בסימונא", "דאגמא"]
def paragraph11 : List String := ["ואין", "מחתכין", "בה", "בשר", "רב", "פפא", "מחתך", "בה", "קרבי", "דגים", "דזיגי", "רבה", "בר", "רב", "הונא", "מחתך", "בה", "עופא", "דרכיך"]

def words : List String := paragraph10 ++ paragraph11
abbrev maySlaughter (reed marshKind : Bool) := !reed || marshKind
abbrev mayCut (splintersVisible softMeat : Bool) := splintersVisible || softMeat

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 14).take 4 = ["אמר", "רב", "פפא", "בסימונא"]) else
  if p = «rabbah-b-rav-huna» then decide ((words.drop 30).take 4 = ["רבה", "בר", "רב", "הונא"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 6).take 8 = ["בין", "בצור", "בין", "בזכוכית", "בין", "בקרומית", "של", "קנה"]) ∧
    ((maySlaughter true m = true ↔ m = true) ∧ maySlaughter false m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (v s : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 34).take 4 = ["מחתך", "בה", "עופא", "דרכיך"]) ∧
    (mayCut v s = false ↔ v = false ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases s <;> decide

end Talmud.ReedStalkForSlaughter
