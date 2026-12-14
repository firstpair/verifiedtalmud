import VerifiedTalmud.Catalog
/-! 153a:8. The flags mark Shmuel’s place and a case sent elsewhere. In Shmuel’s place, without sending it away, a ruling like Rav is excluded. He sent the man to Rav Yirmeya bar Abba in Shum Tamya, where the ruling could follow Rav. -/
namespace Talmud.ShmuelsPlaceSentToShumTamya
open Catalog

def words : List String := ["ההוא", "דאתא", "לקמיה", "דרב", "נחמן", "לנהרדעא", "שדריה", "לקמיה", "דר'", "ירמיה", "בר", "אבא", "לשום", "טמיא", "אמר", "הכא", "אתרא", "דשמואל", "היכי", "נעביד", "כוותיה", "דרב"]

abbrev mayRuleLikeRav (inShmuelsPlace sentElsewhere : Bool) := !inShmuelsPlace || sentElsewhere

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 3).take 3 = ["דרב", "נחמן", "לנהרדעא"]) else
  if p = «rav-yirmeyah-b-abba» then decide ((words.drop 9).take 3 = ["ירמיה", "בר", "אבא"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 16).take 2 = ["אתרא", "דשמואל"]) else
  if p = «rav» then decide ((words.drop 20).take 2 = ["כוותיה", "דרב"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-yirmeyah-b-abba» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav» = true ∧
     (words.drop 15).take 7 = ["הכא", "אתרא", "דשמואל", "היכי", "נעביד", "כוותיה", "דרב"]) ∧
    (mayRuleLikeRav true false = false ∧ mayRuleLikeRav false s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-yirmeyah-b-abba» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav» = true ∧
     (words.drop 6).take 8 = ["שדריה", "לקמיה", "דר'", "ירמיה", "בר", "אבא", "לשום", "טמיא"]) ∧
    (mayRuleLikeRav p true = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.ShmuelsPlaceSentToShumTamya
