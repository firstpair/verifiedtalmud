import VerifiedTalmud.Catalog
/-! 47a:12. Count Rav and Shmuel and then the newcomer, Rav Shimi bar Ḥiyya, who has no catalog entry. Rav’s question concerns joining them. That three are needed for the joint invitation is assumed from the wider discussion. -/
namespace Talmud.ThirdDinerArrives
open Catalog

def words : List String := ["רב", "ושמואל", "הוו", "יתבי", "בסעודתא", "אתא", "רב", "שימי", "בר", "חייא", "הוה", "קמסרהב", "ואכיל", "א\"ל", "רב", "מה", "דעתך", "לאיצטרופי", "בהדן", "אנן", "אכילנא", "לן", "א\"ל", "שמואל", "אלו", "מייתו", "לי", "ארדיליא", "וגוזליא", "לאבא", "מי", "לא", "אכלינן"]

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 1 = ["רב"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 1).take 1 = ["ושמואל"]) else
  false

theorem textualCase (seated arrived : Nat) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 10 = ["רב", "ושמואל", "הוו", "יתבי", "בסעודתא", "אתא", "רב", "שימי", "בר", "חייא"]) ∧
    (seated = 2 → arrived = 1 → seated + arrived = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (seated : Nat) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 15).take 7 = ["מה", "דעתך", "לאיצטרופי", "בהדן", "אנן", "אכילנא", "לן"]) ∧
    (seated = 2 → seated < 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ThirdDinerArrives
