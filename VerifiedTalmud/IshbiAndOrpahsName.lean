import VerifiedTalmud.Catalog
/-! 95a:15. The flags record that his mother was named to him and that she was dead. He is not named in this paragraph, so he is not linked. Go and find Orpah your mother in the grave; then he weakened and they killed him, and David’s men swore he would not go to war again. -/
namespace Talmud.IshbiAndOrpahsName
open Catalog

def words : List String := ["הוה", "קא", "רדיף", "בתרייהו", "כי", "מטא", "קובי", "אמרי", "קום", "ביה", "כי", "מטא", "בי", "תרי", "אמרי", "בתרי", "גוריין", "קטלוה", "לאריא", "אמרי", "ליה", "זיל", "אשתכח", "לערפה", "אימיך", "בקיברא", "כי", "אדכרו", "ליה", "שמא", "דאימיה", "כחש", "חיליה", "וקטליה", "היינו", "דכתיב", "(שמואל", "ב", "כא,", "יז)", "אז", "נשבעו", "אנשי", "דוד", "לו", "לאמר", "לא", "תצא", "עוד", "אתנו", "למלחמה", "ולא", "תכבה", "את", "נר", "ישראל"]

abbrev strengthFailed (motherNamed motherDead : Bool) := motherNamed && motherDead

def inPassage (p : Person) : Bool :=
  if p = «orpah» then decide ((words.drop 23).take 2 = ["לערפה", "אימיך"]) else
  if p = «king-david» then decide ((words.drop 42).take 2 = ["אנשי", "דוד"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «orpah» = true ∧
     inPassage «king-david» = true ∧
     (words.drop 26).take 7 = ["כי", "אדכרו", "ליה", "שמא", "דאימיה", "כחש", "חיליה"]) ∧
    (strengthFailed false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence  :
    (inPassage «orpah» = true ∧
     inPassage «king-david» = true ∧
     (words.drop 22).take 4 = ["אשתכח", "לערפה", "אימיך", "בקיברא"]) ∧
    (strengthFailed true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.IshbiAndOrpahsName
