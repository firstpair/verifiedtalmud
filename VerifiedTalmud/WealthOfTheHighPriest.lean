import VerifiedTalmud.Catalog
/-! 18a:9–10. Strength, beauty, wisdom and wealth. In the Second Temple, when the office could be had for money, as when Marta bat Baitos brought King Yannai a measure of dinars to appoint Yehoshua ben Gamla. Rabbi Asi, who reports it, is left unnamed. -/
namespace Talmud.WealthOfTheHighPriest
open Catalog

def paragraph9 : List String := ["והתניא", "(ויקרא", "כא,", "י)", "והכהן", "הגדול", "מאחיו", "שיהא", "גדול", "מאחיו", "בכח", "בנוי", "בחכמה", "ובעושר", "אחרים", "אומרים", "מנין", "שאם", "אין", "לו", "שאחיו", "הכהנים", "מגדלין", "אותו", "ת\"ל", "והכהן", "הגדול", "מאחיו", "גדלהו", "משל", "אחיו"]
def paragraph10 : List String := ["אמר", "רב", "יוסף", "לא", "קשיא", "כאן", "במקדש", "ראשון", "כאן", "במקדש", "שני", "דאמר", "ר'", "אסי", "תרקבא", "דדינרי", "עיילא", "ליה", "מרתא", "בת", "בייתוס", "לינאי", "מלכא", "על", "דאוקמיה", "ליהושע", "בן", "גמלא", "בכהני", "רברבי"]

def words : List String := paragraph9 ++ paragraph10
abbrev mayBeUnlearned (secondTemple appointedForMoney : Bool) := secondTemple && appointedForMoney

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 31).take 5 = ["אמר", "רב", "יוסף", "לא", "קשיא"]) else
  if p = «marta-the-daughter-of-boethus» then decide ((words.drop 49).take 3 = ["מרתא", "בת", "בייתוס"]) else
  if p = «yannai» then decide ((words.drop 52).take 2 = ["לינאי", "מלכא"]) else
  if p = «yehoshua-b-gamla» then decide ((words.drop 56).take 3 = ["ליהושע", "בן", "גמלא"]) else
  false

theorem textualCase (a b c d : Nat) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «marta-the-daughter-of-boethus» = true ∧
     inPassage «yannai» = true ∧
     inPassage «yehoshua-b-gamla» = true ∧
     (words.drop 10).take 4 = ["בכח", "בנוי", "בחכמה", "ובעושר"]) ∧
    (a = 1 → b = 1 → c = 1 → d = 1 → a + b + c + d = 4) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (s m : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «marta-the-daughter-of-boethus» = true ∧
     inPassage «yannai» = true ∧
     inPassage «yehoshua-b-gamla» = true ∧
     (words.drop 36).take 6 = ["כאן", "במקדש", "ראשון", "כאן", "במקדש", "שני"]) ∧
    (mayBeUnlearned s m = true ↔ s = true ∧ m = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases m <;> decide

end Talmud.WealthOfTheHighPriest
