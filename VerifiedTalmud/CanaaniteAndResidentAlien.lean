import VerifiedTalmud.Catalog
/-! 113b:2–3. The flags mark which class a teaching concerns. He assigns one to the Canaanite and the other to the resident alien. A true flag marks a full convert, whom the teaching excludes. -/
namespace Talmud.CanaaniteAndResidentAlien
open Catalog

def paragraph2 : List String := ["אמר", "רב", "יוסף", "לא", "קשיא", "הא", "בכנעני", "הא", "בגר", "תושב"]
def paragraph3 : List String := ["אמר", "ליה", "אביי", "והא", "תרוייהו", "גבי", "הדדי", "כתיבי", "לא", "לך", "אלא", "לגר", "שנאמר", "(ויקרא", "כה,", "מז)", "לגר", "ולא", "לגר", "צדק", "אלא", "לגר", "תושב", "שנאמר", "לגר", "תושב"]

def words : List String := paragraph2 ++ paragraph3
abbrev sameCase (canaanite residentAlien : Bool) := canaanite == residentAlien
abbrev residentAlien (convert : Bool) := !convert

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 0).take 3 = ["אמר", "רב", "יוסף"]) else
  if p = «abaye» then decide ((words.drop 12).take 2 = ["אביי", "והא"]) else
  false

theorem textualCase (x : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 5).take 5 = ["הא", "בכנעני", "הא", "בגר", "תושב"]) ∧
    (sameCase true false = false) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (c : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 26).take 7 = ["לגר", "ולא", "לגר", "צדק", "אלא", "לגר", "תושב"]) ∧
    (residentAlien c = true ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.CanaaniteAndResidentAlien
