import VerifiedTalmud.Catalog
/-! 88a:10–12. The flags mark the scribe signing as a witness and one witness signing. Only when the scribe signed is the document valid with one more witness; his handwriting in the text is not enough. Rav Ḥisda attributes the mishna to Rabbi Yosei, the Tanna. Only the scribe’s handwriting and one witness’s signature were recognised. Rabbi Abbahu was inclined to uphold it; Rabbi Yirmeya objected that the mishna requires the scribe’s signature. -/
namespace Talmud.ScribeSignedAsWitness
open Catalog

def paragraph10 : List String := ["גט", "שכתבו", "עברית", "וכו'", "כתב", "סופר", "ועד", "כשר:", "א\"ר", "ירמיה", "חתם", "סופר", "שנינו"]
def paragraph11 : List String := ["א\"ר", "חסדא", "הא", "מני", "ר'", "יוסי", "היא"]
def paragraph12 : List String := ["ההיא", "כתובת", "חתנים", "דאתיא", "לקמיה", "דר'", "אבהו", "דהוו", "ידעי", "ליה", "לטופסא", "ולחתימת", "ידא", "דחד", "סהדא", "סבר", "לאכשורה", "א\"ל", "ר'", "ירמיה", "חתם", "סופר", "שנינו:"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev valid (scribeSigned witnessSigned : Bool) : Bool := scribeSigned && witnessSigned
abbrev abbahuInclined (formulaKnown witnessSigned : Bool) : Bool := formulaKnown && witnessSigned

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 38).take 2 = ["ר'", "ירמיה"]) else
  if p = «rav-chisda» then decide ((words.drop 14).take 1 = ["חסדא"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 17).take 2 = ["ר'", "יוסי"]) else
  if p = «rabbi-abahu» then decide ((words.drop 25).take 2 = ["דר'", "אבהו"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 8).take 5 = ["א\"ר", "ירמיה", "חתם", "סופר", "שנינו"]) ∧
    (valid true w = w ∧ valid false w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence  :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 35).take 5 = ["סבר", "לאכשורה", "א\"ל", "ר'", "ירמיה"]) ∧
    (abbahuInclined true true = true ∧ valid false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ScribeSignedAsWitness
