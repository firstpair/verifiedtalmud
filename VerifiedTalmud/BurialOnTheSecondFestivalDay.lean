import VerifiedTalmud.Catalog
/-! 139b:1–2. The first flag says the death fell on the second Festival day, the second that this is certain. Rabbi Yoḥanan rules that gentiles attend to him. Same flags. Rava rules that Jews attend to the burial on the second day, even of Rosh HaShana. -/
namespace Talmud.BurialOnTheSecondFestivalDay
open Catalog

def paragraph1 : List String := ["ולא", "ידענא", "אי", "מלפניה", "אי", "מלאחריה", "ואתו", "לקמיה", "דרבי", "יוחנן", "ואמר", "להו", "יתעסקו", "ביה", "עממין"]
def paragraph2 : List String := ["ואמר", "רבא", "מת", "בי\"ט", "ראשון", "יתעסקו", "בו", "עממין", "ביום", "טוב", "שני", "יתעסקו", "בו", "ישראל", "ואפילו", "ביו\"ט", "שני", "של", "ראש", "השנה", "מה", "שאין", "כן", "בביצה", "לפי", "שאינן", "בני", "תורה:"]

def words : List String := paragraph1 ++ paragraph2
abbrev jewsBury (secondDay certain : Bool) : Bool := secondDay && certain

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 8).take 2 = ["דרבי", "יוחנן"]) else
  if p = «rava» then decide ((words.drop 16).take 1 = ["רבא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rava» = true ∧
     (words.drop 12).take 3 = ["יתעסקו", "ביה", "עממין"]) ∧
    (jewsBury s false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rava» = true ∧
     (words.drop 23).take 6 = ["ביום", "טוב", "שני", "יתעסקו", "בו", "ישראל"]) ∧
    (jewsBury s true = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.BurialOnTheSecondFestivalDay
