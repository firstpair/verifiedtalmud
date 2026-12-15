import VerifiedTalmud.Catalog
/-! 28a:20–21. Avuh bar Ihi and Minyamin bar Ihi (the Hebrew spells מנימן) each claim one merit: one never gazed at a wicked gentile, the other never formed a partnership with one. The Gemara does not say which said which. Rabbi Zeira lists seven practices, from never being strict in his house to never calling a friend by a nickname. -/
namespace Talmud.SonsOfIhiAndZeirasLongevity
open Catalog

def paragraph20 : List String := ["אבוה", "בר", "איהי", "ומנימן", "בר", "איהי", "חד", "אמר", "תיתי", "לי", "דלא", "אסתכלי", "בכותי", "וחד", "אמר", "תיתי", "לי", "דלא", "עבדי", "שותפות", "בהדי", "כותי"]
def paragraph21 : List String := ["שאלו", "תלמידיו", "את", "ר'", "זירא", "במה", "הארכת", "ימים", "אמר", "להם", "מימי", "לא", "הקפדתי", "בתוך", "ביתי", "ולא", "צעדתי", "בפני", "מי", "שגדול", "ממני", "ולא", "הרהרתי", "במבואות", "המטונפות", "ולא", "הלכתי", "ד\"א", "בלא", "תורה", "ובלא", "תפילין", "ולא", "ישנתי", "בבית", "המדרש", "לא", "שינת", "קבע", "ולא", "שינת", "עראי", "ולא", "ששתי", "בתקלת", "חבירי", "ולא", "קראתי", "לחבירי", "(בחניכתו)", "ואמרי", "לה", "(בחכינתו):"]

def words : List String := paragraph20 ++ paragraph21
abbrev brothers : List Person := [«avuah-b-ihi», «minyamin-b-ihi»]
abbrev zeiraPractices : List String := ["not strict at home","not ahead of a greater one","no Torah thought in filthy alleys","no four cubits without Torah and tefillin","no sleep in the study hall","no joy at a friend’s fall","no nickname for a friend"]
abbrev longLife (p : Person) (n : Nat) : Bool := decide (p = «rav-zera») && n == zeiraPractices.length

def inPassage (p : Person) : Bool :=
  if p = «avuah-b-ihi» then decide ((words.drop 0).take 3 = ["אבוה", "בר", "איהי"]) else
  if p = «minyamin-b-ihi» then decide ((words.drop 3).take 3 = ["ומנימן", "בר", "איהי"]) else
  if p = «rav-zera» then decide ((words.drop 25).take 2 = ["ר'", "זירא"]) else
  false

theorem textualCase  :
    (inPassage «avuah-b-ihi» = true ∧
     inPassage «minyamin-b-ihi» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 6).take 16 = ["חד", "אמר", "תיתי", "לי", "דלא", "אסתכלי", "בכותי", "וחד", "אמר", "תיתי", "לי", "דלא", "עבדי", "שותפות", "בהדי", "כותי"]) ∧
    (brothers.length = 2 ∧ ∀ p ∈ brothers, p = «avuah-b-ihi» ∨ p = «minyamin-b-ihi») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «avuah-b-ihi» = true ∧
     inPassage «minyamin-b-ihi» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 32).take 11 = ["מימי", "לא", "הקפדתי", "בתוך", "ביתי", "ולא", "צעדתי", "בפני", "מי", "שגדול", "ממני"]) ∧
    (zeiraPractices.length = 7 ∧ longLife «rav-zera» 7 = true ∧ longLife «rav-zera» 6 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SonsOfIhiAndZeirasLongevity
