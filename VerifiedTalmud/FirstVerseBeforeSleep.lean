import VerifiedTalmud.Catalog
/-! 13b:21. The first flag marks the first verse and the second the rest of Shema. Rabbi Ila son of Rav Shmuel bar Marta, who reports Rav, has no catalog entry. The first flag marks the first verse and the second that he is asleep. Rabba, Rav Yosef son of Rabba’s father, acted the same way; he is taken to be Rabba bar Naḥmani. Daru and Rav Yosef son of Rabba have no catalog entries. -/
namespace Talmud.FirstVerseBeforeSleep
open Catalog

def words : List String := ["אמר", "ר'", "אילא", "בריה", "דרב", "שמואל", "בר", "מרתא", "משמיה", "דרב", "אמר", "שמע", "ישראל", "ה'", "אלהינו", "ה'", "אחד", "ונאנס", "בשינה", "יצא", "אמר", "ליה", "רב", "נחמן", "לדרו", "עבדיה", "בפסוקא", "קמא", "צערן", "טפי", "לא", "תצערן", "אמר", "ליה", "רב", "יוסף", "לרב", "יוסף", "בריה", "דרבה", "אבוך", "היכי", "הוה", "עביד", "אמר", "ליה", "בפסוקא", "קמא", "הוה", "קא", "מצער", "נפשיה", "טפי", "לא", "הוה", "מצער", "נפשיה"]

abbrev obligationMet (firstVerse remainder : Bool) := firstVerse || (firstVerse && remainder)
abbrev wake (inFirstVerse asleep : Bool) := inFirstVerse && asleep

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 8).take 3 = ["משמיה", "דרב", "אמר"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 20).take 4 = ["אמר", "ליה", "רב", "נחמן"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 32).take 5 = ["אמר", "ליה", "רב", "יוסף", "לרב"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 38).take 3 = ["בריה", "דרבה", "אבוך"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 17).take 3 = ["ונאנס", "בשינה", "יצא"]) ∧
    (obligationMet true r = true ∧ obligationMet false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (a : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 26).take 6 = ["בפסוקא", "קמא", "צערן", "טפי", "לא", "תצערן"]) ∧
    (wake true a = a ∧ wake false a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.FirstVerseBeforeSleep
