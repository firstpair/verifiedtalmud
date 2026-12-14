import VerifiedTalmud.Catalog
/-! 70a:10–12. The flags mark a gentile touching the wine and certainty that one did. Most thieves there were Jews, so no gentile touch is established and the wine stays permitted; Shmuel ruled the same in Nehardea. The flags mark doubt whether he entered the impure field and doubt whether he touched the impurity. Doubtful entry is pure; doubtful contact is impure. -/
namespace Talmud.ThievesWhoOpenedWineBarrels
open Catalog

def paragraph10 : List String := ["הנהו", "גנבי", "דסלקי", "לפומבדיתא", "ופתחו", "חביתא", "טובא", "אמר", "רבא", "חמרא", "שרי", "מ\"ט", "רובא", "גנבי", "ישראל", "נינהו", "הוה", "עובדא", "בנהרדעי", "ואמר", "שמואל", "חמרא", "שרי"]
def paragraph11 : List String := ["כמאן", "כרבי", "אליעזר", "דאמר", "ספק", "ביאה", "טהור"]
def paragraph12 : List String := ["דתנן", "הנכנס", "לבקעה", "בימות", "הגשמים", "וטומאה", "בשדה", "פלונית", "ואמר", "הלכתי", "במקום", "הלז", "ואיני", "יודע", "אם", "נכנסתי", "לאותה", "שדה", "אם", "לא", "נכנסתי", "ר\"א", "אומר", "ספק", "ביאה", "טהור", "ספק", "מגע", "טמא"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev wineForbidden (gentileTouched certain : Bool) := gentileTouched && certain
abbrev pureUnderEliezer (doubtfulEntry doubtfulContact : Bool) := doubtfulEntry && !doubtfulContact

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 7).take 2 = ["אמר", "רבא"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 20).take 1 = ["שמואל"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 24).take 2 = ["כרבי", "אליעזר"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rava» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 12).take 4 = ["רובא", "גנבי", "ישראל", "נינהו"]) ∧
    (wineForbidden g false = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (e : Bool) :
    (inPassage «rava» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 53).take 6 = ["ספק", "ביאה", "טהור", "ספק", "מגע", "טמא"]) ∧
    (pureUnderEliezer true false = true ∧ pureUnderEliezer e true = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.ThievesWhoOpenedWineBarrels
