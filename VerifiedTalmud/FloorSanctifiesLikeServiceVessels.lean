import VerifiedTalmud.Catalog
/-! 24a:3–4. The flags say he stands on a vessel, on an animal or on another’s feet. Like a service vessel, the floor must have nothing between it and the priest, so any of the three disqualifies. The numbers stand for the cases taught: 0 a vessel, 1 an animal, 2 another’s feet. None can be inferred from another, since an animal is flesh and another person is a human being. -/
namespace Talmud.FloorSanctifiesLikeServiceVessels
open Catalog

def paragraph3 : List String := ["עומד", "על", "גבי", "כלים", "על", "גבי", "בהמה", "על", "גבי", "רגלי", "חבירו", "פסול:", "מנלן", "דתנא", "דבי", "רבי", "ישמעאל", "הואיל", "ורצפה", "מקדשת", "וכלי", "שרת", "מקדשים", "מה", "כלי", "שרת", "לא", "יהא", "דבר", "חוצץ", "בינו", "לבין", "כלי", "שרת", "אף", "רצפה", "לא", "יהא", "דבר", "חוצץ", "בינו", "לבין", "הרצפה"]
def paragraph4 : List String := ["וצריכא", "דאי", "אשמעינן", "כלי", "משום", "דלאו", "מינא", "דבשר", "נינהו", "אבל", "בהמה", "דמינא", "דבשר", "הוא", "אימא", "לא", "ואי", "אשמעינן", "בהמה", "דלא", "מינא", "דאדם", "הוא", "אבל", "חבירו", "דאדם", "הוא", "אימא", "לא", "צריכא"]

def words : List String := paragraph3 ++ paragraph4
abbrev interposes (onVessel onAnimal onFriend : Bool) : Bool := onVessel || onAnimal || onFriend
abbrev inferable (taught target : Nat) : Bool := decide (taught = target)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 14).take 3 = ["דבי", "רבי", "ישמעאל"]) else
  false

theorem textualCase (v a : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 36).take 7 = ["לא", "יהא", "דבר", "חוצץ", "בינו", "לבין", "הרצפה"]) ∧
    (interposes v a true = true ∧ interposes false false false = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases a <;> decide

theorem consequence  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 43).take 4 = ["וצריכא", "דאי", "אשמעינן", "כלי"]) ∧
    (inferable 0 1 = false ∧ inferable 1 2 = false ∧ inferable 2 2 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FloorSanctifiesLikeServiceVessels
