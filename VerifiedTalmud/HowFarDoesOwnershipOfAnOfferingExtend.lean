import VerifiedTalmud.Catalog
/-! 12b:14. Rava challenges Rav Naḥman. Compare an unrestricted living-animal reading of Rabbi Yosei HaGelili with the reply distinguishing a priestly entitlement to an animal fit for sacrifice. Track only this argument for ownership. Under Rabbi Shimon’s restriction on bringing it initially, set present eligibility to false. Unlike assigning the two texts to different opinions, this distinguishes the cases within the priestly-gift qualification. -/
namespace Talmud.HowFarDoesOwnershipOfAnOfferingExtend
open Catalog

def words : List String := ["ואם", "איתא", "דכי", "א\"ר", "יוסי", "הגלילי", "ממונו", "הוא", "מחיים"]
def context12bp13 : List String := ["ומשני", "רבינא", "בבכור", "בחו\"ל", "ואליבא", "דר\"ש", "דאמר", "אם", "באו", "תמימים", "יקרבו", "אם", "באו", "אין", "לכתחלה", "לא"]
def context12bp12 : List String := ["ואיתיביה", "רבא", "לר\"נ", "ומעלה", "מעל", "בה'", "לרבות", "קדשים", "קלים.", "שהן", "ממונו", "דברי", "ר'", "יוסי", "הגלילי"]
def context13ap1 : List String := ["לישני", "הא", "רבי", "יוסי", "הגלילי", "הא", "רבנן"]
def context13ap2 : List String := ["(אמר", "ליה)", "מתנות", "כהונה", "קאמרת", "שאני", "מתנות", "כהונה", "דכי", "קא", "זכו", "משלחן", "גבוה", "קא", "זכו"]


def claimant (alive priestly fit : Bool) := alive && !(priestly && fit)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-hagelili» then decide ((words.drop 4).take 2 = ["יוסי", "הגלילי"]) else
  if p = «ravina-(i)» then decide ((context12bp13.drop 0).take 2 = ["ומשני", "רבינא"]) else
  if p = «shimon-bar-yochai» then decide ((context12bp13.drop 5).take 1 = ["דר\"ש"]) else
  if p = «rava» then decide ((context12bp12.drop 0).take 2 = ["ואיתיביה", "רבא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((context12bp12.drop 2).take 1 = ["לר\"נ"]) else
  false

theorem qualification (priest fit : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 2).take 7 = ["דכי", "א\"ר", "יוסי", "הגלילי", "ממונו", "הוא", "מחיים"]) ∧
    ((claimant true priest fit ≠ true ↔ priest = true ∧ fit = true)) := by
  refine ⟨by decide, ?_⟩
  cases priest <;> cases fit <;> decide

theorem alternative (alive : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     inPassage «ravina-(i)» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (context13ap1.drop 0).take 7 = ["לישני", "הא", "רבי", "יוסי", "הגלילי", "הא", "רבנן"] ∧
     (context13ap2.drop 5).take 3 = ["שאני", "מתנות", "כהונה"] ∧
     (words.drop 0).take 2 = ["ואם", "איתא"]) ∧
    (claimant alive true false = alive ∧ claimant alive true true = false) := by
  refine ⟨by decide, ?_⟩
  cases alive <;> decide

end Talmud.HowFarDoesOwnershipOfAnOfferingExtend
