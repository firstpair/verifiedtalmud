import VerifiedTalmud.Catalog
/-! 110a:17. The flags mark a son of Korah and a place fortified for him in Gehenna. They sat upon it and sang. The flags mark that Moses and his Torah are true and that the swallowed men are liars. The voices affirmed both. -/
namespace Talmud.KorahsSonsSangInGehenna
open Catalog

def words : List String := ["(במדבר", "כו,", "יא)", "ובני", "קרח", "לא", "מתו", "תנא", "משום", "רבינו", "אמרו", "מקום", "נתבצר", "להם", "בגיהנם", "וישבו", "עליו", "ואמרו", "שירה", "אמר", "רבה", "בר", "בר", "חנה", "זימנא", "חדא", "הוה", "קאזלינא", "באורחא", "אמר", "לי", "ההוא", "טייעא", "תא", "ואחוי", "לך", "בלועי", "דקרח", "אזיל", "חזא", "תרי", "בזעי", "דהוה", "קא", "נפק", "קיטרא", "מנייהו", "שקל", "גבבא", "דעמרא", "אמשיי'", "מיא", "ואותביה", "בריש", "רומחיה", "ואחלפי'", "התם", "איחרך", "א\"ל", "אצית", "מה", "שמעת", "ושמעית", "דהוו", "קאמרי", "הכי", "משה", "ותורתו", "אמת", "והן", "בדאים"]

abbrev survived (sonOfKorah placeFortified : Bool) : Bool := sonOfKorah && placeFortified
abbrev confession (mosesTrue theyLie : Bool) : Bool := mosesTrue && theyLie

def inPassage (p : Person) : Bool :=
  if p = «korach» then decide ((words.drop 3).take 4 = ["ובני", "קרח", "לא", "מתו"]) else
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 19).take 5 = ["אמר", "רבה", "בר", "בר", "חנה"]) else
  if p = «moses» then decide ((words.drop 66).take 3 = ["משה", "ותורתו", "אמת"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «korach» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «moses» = true ∧
     (words.drop 11).take 4 = ["מקום", "נתבצר", "להם", "בגיהנם"]) ∧
    (survived true true = true ∧ survived s false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (m : Bool) :
    (inPassage «korach» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «moses» = true ∧
     (words.drop 66).take 5 = ["משה", "ותורתו", "אמת", "והן", "בדאים"]) ∧
    (confession true true = true ∧ confession m false = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.KorahsSonsSangInGehenna
