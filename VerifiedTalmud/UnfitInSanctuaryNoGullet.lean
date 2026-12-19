import VerifiedTalmud.Catalog
/-! 68b:1–2. The flag says whether flaw arose in sanctity. Defiles. -/
namespace Talmud.UnfitInSanctuaryNoGullet
open Catalog

def paragraph1 : List String := ["תורין", "שלא", "הגיע", "זמנן", "ובני", "יונה", "שעבר", "זמנן", "שיבשה", "גפה", "שניסמית", "עינה", "ושנקטעה", "רגלה", "מטמא", "בבית", "הבליעה"]
def paragraph2 : List String := ["זה", "הכלל", "כל", "שפסולו", "בקודש", "אינו", "מטמא", "בבית", "הבליעה", "לא", "היה", "פסולו", "בקודש", "מטמא", "בבית", "הבליעה:"]

def words : List String := paragraph1 ++ paragraph2
abbrev defiles5527 (sacredFlaw : Bool) : Bool := !sacredFlaw

theorem textualCase  :
    ((words.drop 19).take 7 = ["כל", "שפסולו", "בקודש", "אינו", "מטמא", "בבית", "הבליעה"]) ∧
    (defiles5527 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 26).take 7 = ["לא", "היה", "פסולו", "בקודש", "מטמא", "בבית", "הבליעה:"]) ∧
    (defiles5527 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UnfitInSanctuaryNoGullet
