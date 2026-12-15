import VerifiedTalmud.Catalog
/-! 126b:10–12. The flags mark that the father called him a “foolish firstborn” and that the father sent people to be healed by his saliva. A mother’s firstborn is also called that, so the nickname proves nothing. By tradition only a father’s firstborn has healing saliva. Plain Rabbi Ḥanina is taken as Rabbi Ḥanina bar Ḥama by convention. -/
namespace Talmud.FathersFirstbornSalivaHeals
open Catalog

def paragraph10 : List String := ["ההוא", "דאתא", "לקמיה", "דרבה", "בר", "בר", "חנה", "א\"ל", "מוחזקני", "בזה", "שהוא", "בכור", "א\"ל", "מנא", "ידעת", "דהוה", "קרי", "ליה", "אבוה", "בוכרא", "סכלא", "דלמא", "בוכרא", "דאמא", "הוא", "דכל", "בוכרא", "דאמא", "נמי", "בוכרא", "סכלא", "קארו", "ליה"]
def paragraph11 : List String := ["ההוא", "דאתא", "לקמיה", "דרבי", "חנינא", "אמר", "ליה", "מוחזקני", "בזה", "שהוא", "בכור", "אמר", "ליה", "מנא", "ידעת", "אמר", "ליה", "דכי", "הוו", "אתו", "לגבי", "אבוה", "אמר", "להו", "זילו", "לגבי", "שכחת", "ברי", "דבוכרא", "הוא", "ומסי", "רוקיה"]
def paragraph12 : List String := ["ודלמא", "בוכרא", "דאמא", "הוא", "גמירי", "בוכרא", "דאבא", "מסי", "רוקיה", "בוכרא", "דאמא", "לא", "מסי", "רוקיה"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev provesFathersFirstborn (calledFoolishFirstborn salivaHeals : Bool) : Bool := salivaHeals

def inPassage (p : Person) : Bool :=
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 4).take 3 = ["בר", "בר", "חנה"]) else
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 37).take 1 = ["חנינא"]) else
  false

theorem textualCase  :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 21).take 4 = ["דלמא", "בוכרא", "דאמא", "הוא"]) ∧
    (provesFathersFirstborn true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Bool) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 70).take 9 = ["בוכרא", "דאבא", "מסי", "רוקיה", "בוכרא", "דאמא", "לא", "מסי", "רוקיה"]) ∧
    (provesFathersFirstborn c true = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.FathersFirstbornSalivaHeals
