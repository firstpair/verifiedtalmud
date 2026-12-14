import VerifiedTalmud.Catalog
/-! 8b:7–8. The first flag marks riding the animal and the second sitting in a wagon. The rider holds the reins; one sitting in the wagon does not. Idi taught that the reins do not acquire, as Rav and Shmuel say in ¶7; so holding them makes no difference. Idi is left unnamed: the catalog has several of that name. -/
namespace Talmud.ReinsDoNotAcquire
open Catalog

def paragraph7 : List String := ["א\"ל", "אברא", "ודכרנן", "נמי", "דאמרי", "ליה", "היכי", "פשיט", "מר", "רכוב", "מיושב", "יושב", "לא", "תפיס", "במוסירה", "רכוב", "תפיס", "במוסירה", "ואמר", "לי", "רב", "ושמואל", "דאמרי", "תרוייהו", "מוסירה", "לא", "קני"]
def paragraph8 : List String := ["איכא", "דאמרי", "א\"ל", "אביי", "לרב", "יוסף", "היכי", "פשיט", "מר", "רכוב", "מיושב", "יושב", "לא", "תפיס", "במוסירה", "רכוב", "תפיס", "במוסירה", "א\"ל", "הכי", "תנא", "אידי", "מוסירה", "לא", "קני"]

def words : List String := paragraph7 ++ paragraph8
abbrev holdsReins (riding inWagon : Bool) := riding && !inWagon
abbrev acquiresByReins (holds reinsAcquire : Bool) := holds && reinsAcquire

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 20).take 2 = ["רב", "ושמואל"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 21).take 2 = ["ושמואל", "דאמרי"]) else
  if p = «abaye» then decide ((words.drop 30).take 3 = ["אביי", "לרב", "יוסף"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 31).take 2 = ["לרב", "יוסף"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 11).take 7 = ["יושב", "לא", "תפיס", "במוסירה", "רכוב", "תפיס", "במוסירה"]) ∧
    (holdsReins true false = true ∧ holdsReins r true = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (h a : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 46).take 6 = ["הכי", "תנא", "אידי", "מוסירה", "לא", "קני"]) ∧
    (acquiresByReins h false = false ∧ acquiresByReins true a = a) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases a <;> decide

end Talmud.ReinsDoNotAcquire
