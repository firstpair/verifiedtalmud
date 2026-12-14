import VerifiedTalmud.Catalog
/-! 23b:14–15. The first flag marks the power he once had, the second that he sent it away. Having sent it away, he no longer prays for such matters. He was often before Rabbi Yosei of Yokrat, then left him and came to Rav Ashi. The flag marks his leaving. Rabbi Yosei bar Avin is assumed to be the Amora the catalog records as Rebbi Yose b. Rebbi Abun. -/
namespace Talmud.PowerToPraySentAway
open Catalog

def paragraph14 : List String := ["הנהו", "תרי", "תלמידי", "דהוו", "קמיה", "דרבי", "יצחק", "בן", "אלישיב", "אמרו", "ליה", "ניבעי", "מר", "רחמי", "עלן", "דניחכים", "טובא", "אמר", "להו", "עמי", "היתה", "ושלחתיה"]
def paragraph15 : List String := ["רבי", "יוסי", "בר", "אבין", "הוה", "שכיח", "קמיה", "דר'", "יוסי", "דמן", "יוקרת", "שבקיה", "ואתא", "לקמיה", "דרב", "אשי"]

def words : List String := paragraph14 ++ paragraph15
abbrev canPray (hadPower sentAway : Bool) : Bool := hadPower && !sentAway
abbrev studiesWith (leftFirstTeacher : Bool) : Person := if leftFirstTeacher then «rav-ashi» else «rabbi-yose-from-yokrat»

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak-b-elyashiv» then decide ((words.drop 5).take 4 = ["דרבי", "יצחק", "בן", "אלישיב"]) else
  if p = «rebbi-yose-b-rebbu-abun» then decide ((words.drop 22).take 4 = ["רבי", "יוסי", "בר", "אבין"]) else
  if p = «rabbi-yose-from-yokrat» then decide ((words.drop 30).take 3 = ["יוסי", "דמן", "יוקרת"]) else
  if p = «rav-ashi» then decide ((words.drop 36).take 2 = ["דרב", "אשי"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-yitzhak-b-elyashiv» = true ∧
     inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     inPassage «rabbi-yose-from-yokrat» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 19).take 3 = ["עמי", "היתה", "ושלחתיה"]) ∧
    (canPray h true = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence  :
    (inPassage «rabbi-yitzhak-b-elyashiv» = true ∧
     inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     inPassage «rabbi-yose-from-yokrat» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 33).take 5 = ["שבקיה", "ואתא", "לקמיה", "דרב", "אשי"]) ∧
    (studiesWith true = «rav-ashi» ∧ studiesWith false = «rabbi-yose-from-yokrat») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PowerToPraySentAway
