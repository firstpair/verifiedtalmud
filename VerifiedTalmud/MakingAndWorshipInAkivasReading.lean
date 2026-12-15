import VerifiedTalmud.Catalog
/-! 52a:5–7. The challenge allows a curse upon making while disputing immediate prohibition of the object. The two proposed object rules differ before worship. For the object already made in the case under discussion, Akiva’s reading waits for worship. The other reading treats the object as already prohibited. -/
namespace Talmud.MakingAndWorshipInAkivasReading
open Catalog

def paragraph5 : List String := ["אימא", "ה\"מ", "למיקם", "גברא", "בחטא", "איתסורי", "לא", "מיתסרא", "אמר", "קרא", "(דברים", "כז,", "טו)", "ארור", "האיש", "אשר", "יעשה", "פסל", "ומסכה", "משעת", "עשייה", "קם", "ליה", "בארור"]
def paragraph6 : List String := ["אימא", "ה\"מ", "למיקם", "גברא", "בארור", "איתסורי", "לא", "מיתסרא", "תועבת", "ה'", "כתיב"]
def paragraph7 : List String := ["ור\"ע", "דבר", "המביא", "לידי", "תועבה"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev objectForbidden (akiva worshipped : Bool) := !akiva || worshipped

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 35).take 1 = ["ור\"ע"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 19).take 5 = ["משעת", "עשייה", "קם", "ליה", "בארור"] ∧
     (words.drop 5).take 3 = ["איתסורי", "לא", "מיתסרא"]) ∧
    (objectForbidden false false = true ∧ objectForbidden true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 36).take 4 = ["דבר", "המביא", "לידי", "תועבה"]) ∧
    (objectForbidden true w = w ∧ objectForbidden false w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.MakingAndWorshipInAkivasReading
