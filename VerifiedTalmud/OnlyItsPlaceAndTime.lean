import VerifiedTalmud.Catalog
/-! 24a:8–10. The flags say whether the item is his wife’s garment, his sons’ garment, or dyed for them. Only its value at its present place and time, not what it would fetch later. -/
namespace Talmud.OnlyItsPlaceAndTime
open Catalog

def paragraph8 : List String := ["מתני׳", "אחד", "המקדיש", "נכסיו", "ואחד", "המעריך", "עצמו", "אין", "לו", "בכסות", "אשתו", "ולא", "בכסות", "בניו", "ולא", "בצבע", "שצבע", "לשמן", "ולא", "בסנדלים", "חדשים", "שלקחן", "לשמן"]
def paragraph9 : List String := ["אע\"פ", "שאמרו", "עבדים", "נמכרין", "בכסותן", "לשבח", "שאם", "תלקח", "לו", "כסות", "בשלשים", "דינר", "משובח", "מנה", "וכן", "פרה", "אם", "ממתינין", "אותה", "לאיטליס", "משובחת", "היא", "וכן", "מרגלית", "אם", "מעלין", "אותה", "לכרך", "משובחת", "היא", "אין", "להקדש", "אלא", "מקומו", "ושעתו:"]
def paragraph10 : List String := ["גמ׳", "ת\"ר", "(ויקרא", "כז,", "כג)", "ונתן", "את", "הערכך", "ביום", "ההוא", "שלא", "ישהה", "מרגלית", "לקלים", "קודש", "לה'", "סתם", "ההקדישות", "לבדק", "הבית:"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev value2233 (here _later : Nat) : Nat := here
abbrev seized2233 (wife sons dyedForThem : Bool) := !(wife || sons || dyedForThem)

theorem textualCase (w s d : Bool) :
    ((words.drop 7).take 11 = ["אין", "לו", "בכסות", "אשתו", "ולא", "בכסות", "בניו", "ולא", "בצבע", "שצבע", "לשמן"]) ∧
    (seized2233 w s d = true ↔ w = false ∧ s = false ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases s <;> cases d <;> decide

theorem consequence  :
    ((words.drop 53).take 5 = ["אין", "להקדש", "אלא", "מקומו", "ושעתו:"]) ∧
    (value2233 30 100 = 30) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OnlyItsPlaceAndTime
