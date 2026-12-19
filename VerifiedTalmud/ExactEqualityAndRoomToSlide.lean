import VerifiedTalmud.Catalog
/-! 15b:14–19. Represent the two formulations attributed to the instruction to Moses by Rav Pappa and Rav Huna son of Rav Yehoshua. Exactly equal lengths distinguish them. Take equal widths in a common unit, with the gap filled by valid roofing. Any extra valid width, as proposed in the replies, meets both tests. -/
namespace Talmud.ExactEqualityAndRoomToSlide
open Catalog

def paragraph14 : List String := ["תנן", "ולא", "יהו", "פירצות", "יתרות", "על", "הבנין", "הא", "כבנין", "מותר"]
def paragraph15 : List String := ["לא", "תימא", "הא", "כבנין", "מותר", "אלא", "אימא", "אם", "בנין", "יתר", "על", "הפירצה", "מותר"]
def paragraph16 : List String := ["אבל", "כבנין", "מאי", "אסור", "אי", "הכי", "ליתני", "לא", "יהו", "פירצות", "כבנין", "קשיא"]
def paragraph17 : List String := ["ת\"ש", "המקרה", "סוכתו", "בשפודין", "או", "בארוכות", "המטה", "אם", "יש", "ריוח", "ביניהן", "כמותן", "כשירה"]
def paragraph18 : List String := ["הכא", "במאי", "עסקינן", "כשנכנס", "ויוצא"]
def paragraph19 : List String := ["והא", "אפשר", "לצמצם"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16 ++ paragraph17 ++ paragraph18 ++ paragraph19
def context15bp12 : List String := ["גמ׳", "איתמר", "פרוץ", "כעומד", "רב", "פפא", "אמר", "מותר", "רב", "הונא", "בריה", "דרב", "יהושע", "אמר", "אסור"]
def context15bp13 : List String := ["רב", "פפא", "אמר", "מותר", "הכי", "אגמריה", "רחמנא", "למשה", "לא", "תפרוץ", "רובה", "רב", "הונא", "בריה", "דרב", "יהושע", "אמר", "אסור", "הכי", "אגמריה", "רחמנא", "למשה", "גדור", "רובה"]
def context15bp20 : List String := ["אמר", "רבי", "אמי", "במעדיף"]
def noMajorityBreach (good gap : Nat) := 2*gap ≤ good+gap
def majorityStanding (good gap : Nat) := good+gap < 2*good
def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((context15bp12.drop 4).take 2 = ["רב", "פפא"]) else
  if p = «rav-huna-b-r-yehoshua» then decide ((context15bp12.drop 8).take 5 = ["רב", "הונא", "בריה", "דרב", "יהושע"]) else
  if p = «moses» then decide ((context15bp13.drop 7).take 1 = ["למשה"]) else
  false

theorem textualCase (good gap : Nat) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-huna-b-r-yehoshua» = true ∧
     inPassage «moses» = true ∧
     (words.drop 1).take 6 = ["ולא", "יהו", "פירצות", "יתרות", "על", "הבנין"] ∧
     (words.drop 17).take 6 = ["אם", "בנין", "יתר", "על", "הפירצה", "מותר"] ∧
     (words.drop 29).take 6 = ["ליתני", "לא", "יהו", "פירצות", "כבנין", "קשיא"]) ∧
    (((context15bp20.drop 3).take 1 = ["במעדיף"]) ∧ ((noMajorityBreach good gap ∧ ¬ majorityStanding good gap) ↔ good = gap)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold noMajorityBreach majorityStanding
  omega

theorem consequence (w extra : Nat) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 36).take 3 = ["המקרה", "סוכתו", "בשפודין"] ∧
     (words.drop 42).take 6 = ["אם", "יש", "ריוח", "ביניהן", "כמותן", "כשירה"] ∧
     (words.drop 51).take 2 = ["כשנכנס", "ויוצא"] ∧
     (words.drop 53).take 3 = ["והא", "אפשר", "לצמצם"]) ∧
    (((context15bp20.drop 3).take 1 = ["במעדיף"]) ∧ ((noMajorityBreach (w+extra) w ∧ majorityStanding (w+extra) w) ↔ 0 < extra)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold noMajorityBreach majorityStanding
  omega

end Talmud.ExactEqualityAndRoomToSlide
