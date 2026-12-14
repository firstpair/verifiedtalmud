import VerifiedTalmud.Catalog
/-! 15a:16–19. A true flag marks a deed in which the seller guarantees the purchase together with its improvements. Rava accepts the consequence Rav Ḥiyya bar Avin draws. A sale carries the clause and a gift does not. -/
namespace Talmud.CreditorSeizesImprovement
open Catalog

def paragraph16 : List String := ["גופא", "אמר", "שמואל", "בעל", "חוב", "גובה", "את", "השבח", "אמר", "רבא", "תדע", "שכך", "כותב", "לו", "מוכר", "ללוקח", "אנא", "איקום", "ואשפי", "ואדכי", "ואמריק", "זביני", "אילין", "אינון", "ועמליהון", "ושבחיהון", "ואיקום", "קדמך", "וצבי", "זבינא", "דנן", "וקביל", "עלוהי"]
def paragraph17 : List String := ["א\"ל", "רב", "חייא", "בר", "אבין", "לרבא", "אלא", "מעתה", "מתנה", "דלא", "כתיב", "ליה", "הכי", "ה\"נ", "דלא", "טריף", "שבחא", "א\"ל", "אין"]
def paragraph18 : List String := ["וכי", "יפה", "כח", "מתנה", "ממכר", "א\"ל", "אין", "יפה", "ויפה"]
def paragraph19 : List String := ["אמר", "רב", "נחמן", "הא", "מתניתא", "מסייע", "ליה", "למר", "שמואל", "והונא", "חברין", "מוקים", "לה", "במילי", "אחריני", "דתניא", "המוכר", "שדה", "לחבירו", "והרי", "היא", "יוצאה", "מתחת", "ידו", "כשהוא", "גובה", "גובה", "את", "הקרן", "מנכסים", "משועבדים", "ושבח", "גובה", "מנכסים", "בני", "חורין"]

def words : List String := paragraph16 ++ paragraph17 ++ paragraph18 ++ paragraph19
abbrev seizesImprovement (clause : Bool) := clause
abbrev keepsImprovement (gift : Bool) := gift

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 1).take 3 = ["אמר", "שמואל", "בעל"]) else
  if p = «rava» then decide ((words.drop 8).take 3 = ["אמר", "רבא", "תדע"]) else
  if p = «rav-hiyya-b-avin» then decide ((words.drop 35).take 3 = ["חייא", "בר", "אבין"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 63).take 1 = ["נחמן"]) else
  if p = «rav-huna» then decide ((words.drop 70).take 2 = ["והונא", "חברין"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-hiyya-b-avin» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 3).take 5 = ["בעל", "חוב", "גובה", "את", "השבח"]) ∧
    (seizesImprovement c = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (g : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-hiyya-b-avin» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 41).take 5 = ["מתנה", "דלא", "כתיב", "ליה", "הכי"] ∧
     (words.drop 58).take 3 = ["אין", "יפה", "ויפה"]) ∧
    (keepsImprovement g = true ↔ seizesImprovement (!g) = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.CreditorSeizesImprovement
