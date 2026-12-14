import VerifiedTalmud.Catalog
/-! 23b:6–7. The first flag marks birth by caesarean section, the second Rabbi Shimon’s view. The baraita disqualifies it and Rabbi Shimon (ר"ש, of the baraita: Shimon bar Yochai) declares it fit. The first flag marks caesarean birth, the second an animal consecrated as an offering. Rabbi Yohanan reports that Rabbi Shimon concedes such an animal does not become consecrated. -/
namespace Talmud.RedHeiferBornByCaesarean
open Catalog

def paragraph6 : List String := ["אלא", "מעתה", "תיפסל", "ביוצא", "דופן", "וכי", "תימא", "ה\"נ", "אלמה", "תניא", "הקדישה", "ביוצא", "דופן", "פסולה", "ור\"ש", "מכשיר"]
def paragraph7 : List String := ["וכי", "תימא", "ר\"ש", "לטעמיה", "דאמר", "יוצא", "דופן", "ולד", "מעליא", "הוא", "והא\"ר", "יוחנן", "מודה", "היה", "ר\"ש", "לענין", "קדשים", "שאינו", "קדוש"]

def words : List String := paragraph6 ++ paragraph7
abbrev heiferFit (caesarean shimonView : Bool) : Bool := !caesarean || shimonView
abbrev consecrationTakes (caesarean forOffering : Bool) : Bool := !(caesarean && forOffering)

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 14).take 2 = ["ור\"ש", "מכשיר"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 27).take 3 = ["יוחנן", "מודה", "היה"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 10).take 4 = ["הקדישה", "ביוצא", "דופן", "פסולה"]) ∧
    (heiferFit true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (o : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 31).take 4 = ["לענין", "קדשים", "שאינו", "קדוש"]) ∧
    (consecrationTakes true o = !o) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.RedHeiferBornByCaesarean
