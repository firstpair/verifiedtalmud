import VerifiedTalmud.Catalog
/-! 19b:13. Use the spoiled figs of Shmuel and Rabba bar Avuh, assumed to remain in place. An outward opening presents the back of earthenware to impurity. In that case the container can itself block the opening. For earthenware the mouth can face inward. For metal even an outward opening leaves the result dependent on the independent stability of the contents. -/
namespace Talmud.TheBarrierOfTheBarrel
open Catalog

def words : List String := ["האי", "חבית", "היכי", "דמיא", "אי", "דפומא", "לבר"]

def context19bp12 : List String := ["גרוגרות", "הא", "חזו", "ליה", "אמר", "שמואל", "בשהתריפו", "וכן", "תני", "רבה", "בר", "אבוה", "בשהתריפו"]
def context19bp10 : List String := ["מיתיבי", "קופה", "מלאה", "תבן", "וחבית", "מלאה", "גרוגרות", "המונחים", "בחלון", "רואין", "כל", "שאילו", "ינטלו", "ויכולין", "תבן", "וגרוגרות", "לעמוד", "בפני", "עצמן", "חוצצין", "ואם", "לאו", "אין", "חוצצין", "והא", "תבן", "חזי", "לבהמתו"]
def context20ap1 : List String := ["היא", "גופה", "תיחוץ", "דהא", "כלי", "חרש", "אינו", "מטמא", "מגבו", "אלא", "דפומא", "לגאו", "ואי", "בעית", "אימא", "לעולם", "דפומא", "לבר", "הכא", "במאי", "עסקינן", "בחבית", "של", "מתכת"]
def blocks (metal outward stands : Bool) := (!metal && outward) || stands
def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((context19bp12.drop 4).take 3 = ["אמר", "שמואל", "בשהתריפו"]) else
  if p = «rabbah-b-avuha» then decide ((context19bp12.drop 9).take 4 = ["רבה", "בר", "אבוה", "בשהתריפו"]) else
  false

theorem textualCase (metal outward : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     (words.drop 0).take 4 = ["האי", "חבית", "היכי", "דמיא"] ∧
     (words.drop 4).take 3 = ["אי", "דפומא", "לבר"]) ∧
    (((context19bp10.drop 15).take 5 = ["וגרוגרות", "לעמוד", "בפני", "עצמן", "חוצצין"] ∧ (context20ap1.drop 4).take 5 = ["כלי", "חרש", "אינו", "מטמא", "מגבו"]) ∧ (blocks metal outward false = blocks metal outward true ↔ metal = false ∧ outward = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases metal <;> cases outward <;> decide

theorem consequence (stable outward : Bool) :
    ((words.drop 4).take 3 = ["אי", "דפומא", "לבר"]) ∧
    (((context19bp10.drop 15).take 5 = ["וגרוגרות", "לעמוד", "בפני", "עצמן", "חוצצין"] ∧ (context20ap1.drop 9).take 3 = ["אלא", "דפומא", "לגאו"] ∧ (context20ap1.drop 15).take 9 = ["לעולם", "דפומא", "לבר", "הכא", "במאי", "עסקינן", "בחבית", "של", "מתכת"]) ∧ (blocks false false stable = stable ∧ blocks true outward stable = stable)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases stable <;> cases outward <;> decide

end Talmud.TheBarrierOfTheBarrel
