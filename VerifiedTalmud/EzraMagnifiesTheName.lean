import VerifiedTalmud.Catalog
/-! 69b:3. Rav Yosef reports Rav’s appeal to the explicit Name. Rav Giddel cites the extended blessing. Evidence for only one of those features separates the proposed explanations. In a model that allows both features in the blessing, the two explanations can both be supported. Neither feature can be omitted from that joint account. -/
namespace Talmud.EzraMagnifiesTheName
open Catalog

def words : List String := ["(נחמיה", "ח,", "ו)", "ויברך", "עזרא", "את", "ה'", "האלהים", "הגדול", "מאי", "גדול", "אמר", "רב", "יוסף", "אמר", "רב", "שגדלו", "בשם", "המפורש", "רב", "גידל", "אמר", "(דברי", "הימים", "א", "טז,", "לו)", "ברוך", "ה'", "אלהי", "ישראל", "מן", "העולם", "ועד", "העולם"]

def reading (p : Person) (explicitName duration : Bool) := if p = «rav» then explicitName else duration

def inPassage (p : Person) : Bool :=
  if p = «ezra» then decide ((words.drop 4).take 1 = ["עזרא"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 12).take 2 = ["רב", "יוסף"]) else
  if p = «rav» then decide ((words.drop 14).take 3 = ["אמר", "רב", "שגדלו"]) else
  if p = «rav-giddel» then decide ((words.drop 19).take 2 = ["רב", "גידל"]) else
  false

theorem textualCase (e d : Bool) :
    (inPassage «ezra» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-giddel» = true ∧
     (words.drop 11).take 8 = ["אמר", "רב", "יוסף", "אמר", "רב", "שגדלו", "בשם", "המפורש"] ∧
     (words.drop 19).take 9 = ["רב", "גידל", "אמר", "(דברי", "הימים", "א", "טז,", "לו)", "ברוך"]) ∧
    (reading «rav» e d ≠ reading «rav-giddel» e d ↔ e ≠ d) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases d <;> decide

theorem consequence (e d : Bool) :
    (inPassage «ezra» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-giddel» = true ∧
     (words.drop 3).take 6 = ["ויברך", "עזרא", "את", "ה'", "האלהים", "הגדול"] ∧
     (words.drop 31).take 4 = ["מן", "העולם", "ועד", "העולם"]) ∧
    ((reading «rav» e d && reading «rav-giddel» e d) = true ↔ e = true ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases d <;> decide

end Talmud.EzraMagnifiesTheName
