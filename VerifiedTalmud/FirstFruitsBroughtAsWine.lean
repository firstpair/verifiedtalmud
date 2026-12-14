import VerifiedTalmud.Catalog
/-! 11a:13–15. The flags mark an offering and its wine libation. Song is said only over the wine, which “gladdens God”. Rabbi Yonatan here is the Amora quoted by Rabbi Shmuel bar Naḥmani. The flags mark that the fruit itself is brought and that pressed grapes are brought. Rabbi Yosei teaches fruit, not beverages, yet grapes pressed into wine still count, so first fruits can come with wine. -/
namespace Talmud.FirstFruitsBroughtAsWine
open Catalog

def paragraph13 : List String := ["א\"ר", "מתנה", "מנין", "לביכורים", "שטעונין", "שירה", "אתיא", "טוב", "טוב", "מהכא"]
def paragraph14 : List String := ["איני", "והא", "א\"ר", "שמואל", "בר", "נחמני", "א\"ר", "יונתן", "מנין", "שאין", "אומרים", "שירה", "אלא", "על", "היין", "שנאמר", "(שופטים", "ט,", "יג)", "ותאמר", "להם", "הגפן", "החדלתי", "את", "תירושי", "המשמח", "אלהים", "ואנשים", "אם", "אנשים", "משמח", "אלהים", "במה", "משמח", "מכאן", "שאין", "אומרים", "שירה", "אלא", "על", "היין"]
def paragraph15 : List String := ["משכחת", "לה", "כדתני", "ר'", "יוסי", "פרי", "אתה", "מביא", "ואי", "אתה", "מביא", "משקין", "הביא", "ענבים", "ודרכן", "מנין", "ת\"ל", "תביא:"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15
abbrev songOver (offering wine : Bool) : Bool := offering && wine
abbrev validFirstFruits (fruit pressedGrapes : Bool) : Bool := fruit || pressedGrapes

def inPassage (p : Person) : Bool :=
  if p = «rav-matenah» then decide ((words.drop 0).take 3 = ["א\"ר", "מתנה", "מנין"]) else
  if p = «rabbi-shmuel-b-nahmani» then decide ((words.drop 13).take 3 = ["שמואל", "בר", "נחמני"]) else
  if p = «rabbi-yonatan» then decide ((words.drop 16).take 3 = ["א\"ר", "יונתן", "מנין"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 53).take 4 = ["כדתני", "ר'", "יוסי", "פרי"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rav-matenah» = true ∧
     inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 18).take 4 = ["מנין", "שאין", "אומרים", "שירה"]) ∧
    (songOver o false = false ∧ songOver true true = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav-matenah» = true ∧
     inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 63).take 4 = ["הביא", "ענבים", "ודרכן", "מנין"]) ∧
    (validFirstFruits false true = true ∧ validFirstFruits true p = true ∧ validFirstFruits false false = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.FirstFruitsBroughtAsWine
