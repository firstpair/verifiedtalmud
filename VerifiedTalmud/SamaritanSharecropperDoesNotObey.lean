import VerifiedTalmud.Catalog
/-! 22a:1–2. The flags mark a tenant who will not obey an instruction to rest and a field called by the owner’s name. A gentile is told and obeys; a Samaritan does not, saying he knows better, so leasing to him is forbidden whatever else holds. He gives two reasons, one and another: the stumbling block before the blind and the field being called by the owner’s name; either suffices, and without both there is no prohibition. -/
namespace Talmud.SamaritanSharecropperDoesNotObey
open Catalog

def paragraph1 : List String := ["אריסותא", "לר\"ש", "בן", "אלעזר", "לית", "ליה", "אלא", "עובד", "כוכבים", "מ\"ט", "מותר", "דאמרינן", "ליה", "וציית", "כותי", "נמי", "אמרינן", "ליה", "וציית", "כותי", "לא", "ציית", "דאמר", "אנא", "גמירנא", "טפי", "מינך"]
def paragraph2 : List String := ["א\"ה", "מאי", "איריא", "מפני", "שנקראת", "על", "שמו", "תיפוק", "ליה", "משום", "(ויקרא", "יט,", "יד)", "לפני", "עור", "לא", "תתן", "מכשול", "חדא", "ועוד", "קאמר", "חדא", "משום", "לפני", "עור", "ועוד", "מפני", "שנקראת", "על", "שמו"]

def words : List String := paragraph1 ++ paragraph2
abbrev leaseForbidden (tenantDisobeys calledByOwnersName : Bool) : Bool := tenantDisobeys || calledByOwnersName

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-elazar» then decide ((words.drop 1).take 3 = ["לר\"ש", "בן", "אלעזר"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 19).take 3 = ["כותי", "לא", "ציית"]) ∧
    (leaseForbidden true c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 45).take 3 = ["חדא", "ועוד", "קאמר"]) ∧
    (leaseForbidden d true = true ∧ leaseForbidden false false = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.SamaritanSharecropperDoesNotObey
