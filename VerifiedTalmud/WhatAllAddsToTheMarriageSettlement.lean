import VerifiedTalmud.Catalog
/-! 17b:10. Mar Kashisha son of Rav Ḥisda asks Rav Ashi about a widow from betrothal. In the proposed reading an additional written amount makes the wording informative only if the supplement is positive and payable. Rabbi Elazar ben Azarya conditions the supplement on marriage. With no written addition, the two treatments of the extra yield the same basic figure, whether one hundred or two hundred. -/
namespace Talmud.WhatAllAddsToTheMarriageSettlement
open Catalog

def words : List String := ["דיקא", "נמי", "דקתני", "גובה", "את", "הכל", "אי", "אמרת", "בשלמא", "דכתב", "לה", "היינו", "דקא", "תני", "גובה", "את", "הכל", "אלא", "אי", "אמרת", "דלא", "כתב", "לה"]
def context17bp7 : List String := ["א\"ל", "מר", "קשישא", "בריה", "דרב", "חסדא", "לרב", "אשי", "ואלמנה", "מן", "האירוסין", "דאית", "לה", "כתובה", "מנא", "לן"]
def context17bp9 : List String := ["וכי", "תימא", "מאי", "למימרא", "לאפוקי", "מדרבי", "אלעזר", "בן", "עזריה", "דאמר", "שלא", "כתב", "לה", "אלא", "על", "מנת", "לכונסה", "אצטריכא", "ליה"]
def context18ap1 : List String := ["מאי", "גובה", "את", "הכל", "מנה", "ומאתים", "הוא", "דאית", "לה"]


def recovery (written allowsExtra : Bool) (basic extra : Nat) :=
  basic + if written && allowsExtra then extra else 0

def inPassage (p : Person) : Bool :=
  if p = «mar-keshisha-son-of-rav-hisda» then decide ((context17bp7.drop 1).take 5 = ["מר", "קשישא", "בריה", "דרב", "חסדא"]) else
  if p = «rav-ashi» then decide ((context17bp7.drop 6).take 2 = ["לרב", "אשי"]) else
  if p = «rabbi-elazar-b-azaryah» then decide ((context17bp9.drop 5).take 4 = ["מדרבי", "אלעזר", "בן", "עזריה"]) else
  false

theorem written (written eligible : Bool) (basic extra : Nat) :
    (inPassage «mar-keshisha-son-of-rav-hisda» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 0).take 6 = ["דיקא", "נמי", "דקתני", "גובה", "את", "הכל"] ∧
     (words.drop 6).take 5 = ["אי", "אמרת", "בשלמא", "דכתב", "לה"]) ∧
    (basic < recovery written eligible basic extra ↔ written = true ∧ eligible = true ∧ 0 < extra) := by
  refine ⟨by decide, ?_⟩
  cases written <;> cases eligible <;> simp [recovery]

theorem unwritten (basic extra : Nat) :
    (inPassage «rabbi-elazar-b-azaryah» = true ∧
     (context18ap1.drop 0).take 9 = ["מאי", "גובה", "את", "הכל", "מנה", "ומאתים", "הוא", "דאית", "לה"] ∧
     (words.drop 17).take 6 = ["אלא", "אי", "אמרת", "דלא", "כתב", "לה"]) ∧
    (recovery false true basic extra = recovery false false basic extra ∧ recovery false true 100 extra = 100 ∧ recovery false true 200 extra = 200) := by
  refine ⟨by decide, ?_⟩
  simp [recovery]

end Talmud.WhatAllAddsToTheMarriageSettlement
