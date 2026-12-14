import VerifiedTalmud.Catalog
/-! 16a:7–8. The list holds the five kinds of damage that are innocuous at first. Ravina reads the mishna as incomplete: there are five innocuous ones, and if forewarned all five are forewarned. The list holds the animals the mishna counts as forewarned by nature: the wolf, the lion, the bear, the leopard, the bardelas and the snake, six in all. The case of an ox damaging in the injured party’s domain is the dispute of Rabbi Tarfon and the Rabbis. -/
namespace Talmud.FiveInnocuousAndSixWildBeasts
open Catalog

def paragraph7 : List String := ["אלא", "אמר", "רבינא", "חסורי", "מחסרא", "והכי", "קתני", "חמשה", "תמים", "הן", "ואם", "הועדו", "חמשתן", "מועדין"]
def paragraph8 : List String := ["ושן", "ורגל", "מועדין", "מתחילתן", "וזהו", "שור", "המועד", "ושור", "המזיק", "ברשות", "הניזק", "מחלוקת", "ר'", "טרפון", "ורבנן", "ויש", "מועדים", "אחרים", "כיוצא", "באלו", "הזאב", "והארי", "והדוב", "והברדלס", "והנמר", "והנחש"]

def words : List String := paragraph7 ++ paragraph8
abbrev innocuousKinds : List String := ["horn", "goring", "biting", "crouching", "kicking"]
abbrev wildBeasts : List String := ["wolf", "lion", "bear", "leopard", "bardelas", "snake"]

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 1).take 3 = ["אמר", "רבינא", "חסורי"]) else
  if p = «rabbi-tarfon» then decide ((words.drop 27).take 2 = ["טרפון", "ורבנן"]) else
  false

theorem textualCase  :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rabbi-tarfon» = true ∧
     (words.drop 3).take 7 = ["חסורי", "מחסרא", "והכי", "קתני", "חמשה", "תמים", "הן"]) ∧
    (innocuousKinds.length = 5) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rabbi-tarfon» = true ∧
     (words.drop 34).take 6 = ["הזאב", "והארי", "והדוב", "והברדלס", "והנמר", "והנחש"]) ∧
    (wildBeasts.length = 6 ∧ wildBeasts.length = innocuousKinds.length + 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FiveInnocuousAndSixWildBeasts
