import VerifiedTalmud.Catalog
/-! 101a:17–18. She loses the addition and, all the more, the principal of one or two hundred; her own property is not part of the forfeit. The arguments are the principal, the addition and her own property. She has not lost her own property: the forfeit touches only what the husband pledged. -/
namespace Talmud.WomenWhoForfeitTheMarriageContract
open Catalog

def paragraph17 : List String := ["נשים", "שאמרו", "חכמים", "יוצאות", "שלא", "בכתובה", "כגון", "עוברת", "על", "דת", "וחברותיה", "אין", "להן", "תוספת", "וכ\"ש", "מנה", "מאתים", "והיוצאת", "משום", "שם", "רע", "נוטלת", "מה", "שלפניה", "ויוצאה"]
def paragraph18 : List String := ["מסייע", "ליה", "לרב", "הונא", "דאמר", "רב", "הונא", "זינתה", "לא", "הפסידה"]

def words : List String := paragraph17 ++ paragraph18
abbrev payout (violated : Bool) (principal addition own : Nat) : Nat := (if violated then 0 else principal + addition) + own

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 27).take 2 = ["לרב", "הונא"]) else
  false

theorem textualCase (p a o : Nat) :
    (inPassage «rav-huna» = true ∧
     (words.drop 11).take 3 = ["אין", "להן", "תוספת"]) ∧
    (payout true p a o = o) := by
  refine ⟨by decide, ?_⟩
  simp [payout] <;> omega

theorem consequence (p a o : Nat) :
    (inPassage «rav-huna» = true ∧
     (words.drop 32).take 3 = ["זינתה", "לא", "הפסידה"]) ∧
    (payout true p a o ≤ payout false p a o ∧ o ≤ payout true p a o) := by
  refine ⟨by decide, ?_⟩
  simp [payout] <;> omega

end Talmud.WomenWhoForfeitTheMarriageContract
