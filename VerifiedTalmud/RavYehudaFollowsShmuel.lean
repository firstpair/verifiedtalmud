import VerifiedTalmud.Catalog
/-! 18a:13. The flags mark that the ruling is Rav Yehuda’s and that a mishna supports the attribution. Abaye traces it to Shmuel on the strength of the mishna he cites. The list gives speaker then listener: Abaye addresses Rav Yosef. Plain Rav Yosef is taken as Rav Yosef bar Ḥiyya. -/
namespace Talmud.RavYehudaFollowsShmuel
open Catalog

def words : List String := ["א\"ל", "אביי", "לרב", "יוסף", "הא", "דרב", "יהודה", "דשמואל", "היא", "דתנן"]

def rulingSource (ruledByRavYehuda mishnaSupports : Bool) : Option Person := if ruledByRavYehuda && mishnaSupports then some «shmuel-(amora)» else none
def exchange : List Person := [«abaye», «rav-yosef-b-chiyya»]

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 2 = ["א\"ל", "אביי"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 2).take 2 = ["לרב", "יוסף"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 5).take 2 = ["דרב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 7).take 1 = ["דשמואל"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 4).take 5 = ["הא", "דרב", "יהודה", "דשמואל", "היא"]) ∧
    (rulingSource true true = some «shmuel-(amora)» ∧ rulingSource true false = none) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 1).take 3 = ["אביי", "לרב", "יוסף"]) ∧
    (exchange.length = 2 ∧ exchange.head? = some «abaye» ∧ exchange.getLast? = some «rav-yosef-b-chiyya») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavYehudaFollowsShmuel
