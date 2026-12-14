import VerifiedTalmud.Catalog
/-! 92a:5–8. The flags record whether the man was a gentile before his circumcision and whether the ruling follows the House of Shammai. The House of Hillel decree lest next year he immerse and eat while impure from a corpse. The same definition. For a Jew there is no fear of confusion, so both Houses let him immerse and eat in the evening. -/
namespace Talmud.ConvertOnPassoverEve
open Catalog

def paragraph5 : List String := ["גר", "שנתגייר", "וכו':", "אמר", "רבה", "בר", "בר", "חנה", "א\"ר", "יוחנן", "מחלוקת", "בערל", "נכרי"]
def paragraph6 : List String := ["דב\"ה", "סברי", "גזירה", "שמא", "יטמא", "לשנה", "הבאה", "ויאמר", "אישתקד", "מי", "לא", "טבלתי", "ואכלתי", "עכשיו", "נמי", "אטבול", "ואוכל", "ולא", "ידע", "דאשתקד", "נכרי", "הוה", "ולא", "מקבל", "טומאה", "עכשיו", "ישראל", "ומקבל", "טומאה"]
def paragraph7 : List String := ["וב\"ש", "סברי", "לא", "גזרינן", "אבל", "ערל", "ישראל", "דברי", "הכל", "טובל", "ואוכל", "את", "פסחו", "לערב", "ולא", "גזרינן", "ערל", "ישראל", "משום", "ערל", "נכרי"]
def paragraph8 : List String := ["תניא", "נמי", "הכי", "אמר", "ר\"ש", "בן", "אלעזר", "לא", "נחלקו", "ב\"ש", "וב\"ה", "על", "ערל", "ישראל", "שטובל", "ואוכל", "את", "פסחו", "לערב", "על", "מה", "נחלקו", "על", "ערל", "נכרי", "שב\"ש", "אומרים", "טובל", "ואוכל", "את", "פסחו", "לערב", "וב\"ה", "אומרים", "הפורש", "מן", "הערלה", "כפורש", "מן", "הקבר:"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8
abbrev mayEatPaschal (wasGentile shammaiView : Bool) := shammaiView || !wasGentile

def inPassage (p : Person) : Bool :=
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 4).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 9).take 1 = ["יוחנן"]) else
  if p = «rabbi-shimon-b-elazar» then decide ((words.drop 67).take 3 = ["ר\"ש", "בן", "אלעזר"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 16).take 10 = ["שמא", "יטמא", "לשנה", "הבאה", "ויאמר", "אישתקד", "מי", "לא", "טבלתי", "ואכלתי"]) ∧
    (mayEatPaschal g false = !g ∧ mayEatPaschal g true = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 46).take 10 = ["אבל", "ערל", "ישראל", "דברי", "הכל", "טובל", "ואוכל", "את", "פסחו", "לערב"]) ∧
    (mayEatPaschal false s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ConvertOnPassoverEve
