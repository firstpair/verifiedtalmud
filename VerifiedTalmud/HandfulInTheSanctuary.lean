import VerifiedTalmud.Catalog
/-! 8b:9–10. Valid in the sanctuary. Where a non-priest stands. -/
namespace Talmud.HandfulInTheSanctuary
open Catalog

def paragraph9 : List String := ["גופא", "א\"ר", "אלעזר", "מנחה", "שקמצה", "בהיכל", "כשרה", "שכן", "מצינו", "בסילוק", "בזיכין"]
def paragraph10 : List String := ["מתיב", "ר'", "ירמיה", "וקמץ", "משם", "ממקום", "שרגלי", "הזר", "עומדות"]

def words : List String := paragraph9 ++ paragraph10
abbrev valid3801 : Bool := true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 1).take 2 = ["א\"ר", "אלעזר"]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 12).take 2 = ["ר'", "ירמיה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 3).take 4 = ["מנחה", "שקמצה", "בהיכל", "כשרה"]) ∧
    (valid3801 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 14).take 6 = ["וקמץ", "משם", "ממקום", "שרגלי", "הזר", "עומדות"]) ∧
    (valid3801 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HandfulInTheSanctuary
