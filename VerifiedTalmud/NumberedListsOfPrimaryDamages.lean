import VerifiedTalmud.Catalog
/-! 5a:10–11. The number of Rabbi Oshaya’s list excludes the further categories of Rabbi Ḥiyya; Rabbi Ḥiyya’s own number excludes no other teacher’s list, only the cases named in the next paragraph. The flags mark an informer and one who renders an offering piggul. Either one is outside the counted list; a case that is neither may be in it. -/
namespace Talmud.NumberedListsOfPrimaryDamages
open Catalog

def paragraph10 : List String := ["בשלמא", "לתנא", "דידן", "תנא", "מניינא", "למעוטי", "דר'", "אושעיא", "ור'", "אושעיא", "תנא", "מניינא", "למעוטי", "דרבי", "חייא", "אלא", "מניינא", "דרבי", "חייא", "למעוטי", "מאי"]
def paragraph11 : List String := ["למעוטי", "מוסר", "ומפגל"]

def words : List String := paragraph10 ++ paragraph11
abbrev excludedBy (p : Person) : Option Person := if p = «rabbi-oshaya» then some «rabbi-chiyya» else none
abbrev inChiyyaList (informer piggul : Bool) : Bool := !informer && !piggul

def inPassage (p : Person) : Bool :=
  if p = «rabbi-oshaya» then decide ((words.drop 6).take 2 = ["דר'", "אושעיא"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 13).take 2 = ["דרבי", "חייא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-oshaya» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 8).take 7 = ["ור'", "אושעיא", "תנא", "מניינא", "למעוטי", "דרבי", "חייא"]) ∧
    (excludedBy «rabbi-oshaya» = some «rabbi-chiyya» ∧ excludedBy «rabbi-chiyya» = none) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (i p : Bool) :
    (inPassage «rabbi-oshaya» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 21).take 3 = ["למעוטי", "מוסר", "ומפגל"]) ∧
    (inChiyyaList true p = false ∧ inChiyyaList i true = false ∧ inChiyyaList false false = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases p <;> decide

end Talmud.NumberedListsOfPrimaryDamages
