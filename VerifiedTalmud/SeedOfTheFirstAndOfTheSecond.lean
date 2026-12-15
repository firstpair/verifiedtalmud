import VerifiedTalmud.Catalog
/-! 42a:6–8. To distinguish the seed of the first husband from the seed of the second. The flags mark remarriage and possible pregnancy; a woman who remarries must wait exactly when she may be pregnant. Plain רב נחמן is Rav Naḥman bar Ya’akov, the catalog entry for him. Converts who remarry must also wait, to distinguish seed sown in sanctity from seed not sown in sanctity. The flags mark conception in sanctity before and after the conversion. -/
namespace Talmud.SeedOfTheFirstAndOfTheSecond
open Catalog

def paragraph6 : List String := ["אמר", "רב", "נחמן", "אמר", "שמואל", "משום", "דאמר", "קרא", "(בראשית", "יז,", "ז)", "להיות", "לך", "לאלהים", "ולזרעך", "אחריך", "להבחין", "בין", "זרעו", "של", "ראשון", "לזרעו", "של", "שני"]
def paragraph7 : List String := ["מתיב", "רבא", "לפיכך", "גר", "וגיורת", "צריכין", "להמתין", "ג'", "חדשים", "הכא", "מאי", "להבחין", "איכא"]
def paragraph8 : List String := ["ה\"נ", "איכא", "להבחין", "בין", "זרע", "שנזרע", "בקדושה", "לזרע", "שלא", "נזרע", "בקדושה"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev mustWait (remarries maybePregnant : Bool) : Bool := remarries && maybePregnant
abbrev distinguish (firstHoly secondHoly : Bool) : Bool := firstHoly != secondHoly

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 0).take 3 = ["אמר", "רב", "נחמן"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 3).take 2 = ["אמר", "שמואל"]) else
  if p = «rava» then decide ((words.drop 24).take 2 = ["מתיב", "רבא"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rava» = true ∧
     (words.drop 16).take 8 = ["להבחין", "בין", "זרעו", "של", "ראשון", "לזרעו", "של", "שני"]) ∧
    (mustWait true p = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rava» = true ∧
     (words.drop 40).take 8 = ["בין", "זרע", "שנזרע", "בקדושה", "לזרע", "שלא", "נזרע", "בקדושה"]) ∧
    (distinguish false true = true ∧ distinguish true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SeedOfTheFirstAndOfTheSecond
