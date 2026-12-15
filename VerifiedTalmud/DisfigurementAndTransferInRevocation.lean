import VerifiedTalmud.Catalog
/-! 53a:3–4. Group the two transactions together. Treat the specified forms of lasting disfigurement as independently sufficient. Count permanent deformation of the face as damage even when no material is removed. Compare a mere display of contempt without a transaction. -/
namespace Talmud.DisfigurementAndTransferInRevocation
open Catalog

def paragraph3 : List String := ["מתני׳", "כיצד", "מבטלה", "קטע", "ראש", "אזנה", "ראש", "חוטמה", "ראש", "אצבעה", "פחסה", "אע\"פ", "שלא", "חיסרה", "ביטלה", "רק", "בפניה", "השתין", "בפניה", "גררה", "זרק", "בה", "את", "הצואה", "הרי", "זו", "אינה", "בטילה", "מכרה", "או", "משכנה", "רבי", "אומר", "ביטל", "וחכ\"א", "לא", "ביטל:"]
def paragraph4 : List String := ["גמ׳", "כי", "לא", "חיסרה", "במאי", "ביטלה", "א\"ר", "זירא", "שפחסה", "בפניה"]

def words : List String := paragraph3 ++ paragraph4
abbrev revoked (damage transaction followRabbi : Bool) := damage || (transaction && followRabbi)

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 31).take 1 = ["רבי"]) else
  if p = «rav-zera» then decide ((words.drop 44).take 1 = ["זירא"]) else
  false

theorem textualCase (d t : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 28).take 9 = ["מכרה", "או", "משכנה", "רבי", "אומר", "ביטל", "וחכ\"א", "לא", "ביטל:"]) ∧
    (revoked d t true ≠ revoked d t false ↔ d = false ∧ t = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases t <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 38).take 5 = ["כי", "לא", "חיסרה", "במאי", "ביטלה"] ∧
     (words.drop 44).take 3 = ["זירא", "שפחסה", "בפניה"]) ∧
    (revoked true false r = true ∧ revoked false false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.DisfigurementAndTransferInRevocation
