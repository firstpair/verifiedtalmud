import VerifiedTalmud.Catalog
/-! 42a:4, 42a:8, 42a:9. Rav and Shmuel exclude collecting an oral loan from purchasers. Assume a written instrument supplies notice. A seller seeks publicity while a borrower avoids lowering the price of his property. In the ordinary cases listed, service, shared management or family access already explains possession. Model this by absence of independent use as evidence of title. Assume a valid gift, partition or qualifying ownerless estate. Each effective lock, fence or opening suffices without a waiting period. -/
namespace Talmud.PublicSalesAndPossessoryActs
open Catalog

def paragraph4 : List String := ["מלוה", "אזביני", "קא", "רמית", "מלוה", "כי", "קא", "יזיף", "בצנעא", "קא", "יזיף", "כי", "היכי", "דלא", "ליתזלו", "נכסיה", "עליה", "זביני", "מאן", "דזבין", "ארעא", "בפרהסיא", "זבין", "כי", "היכי", "דליפוק", "לה", "קלא"]
def paragraph8 : List String := ["מתני׳", "האומנין", "והשותפין", "והאריסין", "והאפוטרופין", "אין", "להם", "חזקה", "לא", "לאיש", "חזקה", "בנכסי", "אשתו", "ולא", "לאשה", "חזקה", "בנכסי", "בעלה", "ולא", "לאב", "בנכסי", "הבן", "ולא", "לבן", "בנכסי", "האב"]
def paragraph9 : List String := ["במה", "דברים", "אמורים", "במחזיק", "אבל", "בנותן", "מתנה", "והאחין", "שחלקו", "והמחזיק", "בנכסי", "הגר", "נעל", "וגדר", "ופרץ", "כל", "שהוא", "הרי", "זו", "חזקה:"]
def context42ap3 : List String := ["וכי", "תימא", "רב", "תנא", "הוא", "ופליג", "והא", "רב", "ושמואל", "דאמרי", "תרוייהו", "מלוה", "על", "פה", "אינו", "גובה", "לא", "מן", "היורשים", "ולא", "מן", "הלקוחות"]
def words : List String := paragraph4 ++ paragraph8 ++ paragraph9

def publicity (sale written : Bool) := sale || written
def inference (ordinary independent : Bool) := ordinary && independent
def immediate (lock fence breach : Bool) := lock || fence || breach

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((context42ap3.drop 6).take 2 = ["והא", "רב"]) else
  if p = «shmuel-(amora)» then decide ((context42ap3.drop 8).take 3 = ["ושמואל", "דאמרי", "תרוייהו"]) else
  false

theorem differentIncentives (written : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 4).take 7 = ["מלוה", "כי", "קא", "יזיף", "בצנעא", "קא", "יזיף"] ∧
     (words.drop 17).take 6 = ["זביני", "מאן", "דזבין", "ארעא", "בפרהסיא", "זבין"]) ∧
    ((publicity true written ≠ publicity false written ↔ written = false)) := by
  refine ⟨by decide, ?_⟩
  cases written <;> decide

theorem permittedAccess (elapsed : Bool) :
    ((words.drop 29).take 7 = ["האומנין", "והשותפין", "והאריסין", "והאפוטרופין", "אין", "להם", "חזקה"] ∧
     (words.drop 46).take 8 = ["ולא", "לאב", "בנכסי", "הבן", "ולא", "לבן", "בנכסי", "האב"]) ∧
    (inference elapsed false = false ∧ inference elapsed true = elapsed) := by
  refine ⟨by decide, ?_⟩
  cases elapsed <;> decide

theorem actOfAcquisition (a b c : Bool) :
    ((words.drop 58).take 8 = ["אבל", "בנותן", "מתנה", "והאחין", "שחלקו", "והמחזיק", "בנכסי", "הגר"] ∧
     (words.drop 66).take 8 = ["נעל", "וגדר", "ופרץ", "כל", "שהוא", "הרי", "זו", "חזקה:"]) ∧
    ((immediate a b c = false ↔ a = false ∧ b = false ∧ c = false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases c <;> decide

end Talmud.PublicSalesAndPossessoryActs
