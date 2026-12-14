import VerifiedTalmud.Catalog
/-! 65b:15–18. The first flag marks that the landlord can remove the tenant, the second that one is lenient in a doubt over a rabbinic prohibition. Where the landlord cannot remove the tenant there is no question: they cannot rent from him. Rabbi Ḥanina is taken to be Rabbi Ḥanina bar Ḥama, Reish Lakish’s contemporary. The flags are as above. Where the landlord can remove the tenant the question was open; Reish Lakish rented at once, being lenient in a rabbinic doubt, and Rabbi Afes in the South approved. -/
namespace Talmud.RentingFromTheInnLandlord
open Catalog

def paragraph15 : List String := ["ר\"ל", "ותלמידי", "דרבי", "חנינא", "איקלעו", "לההוא", "פונדק", "ולא", "הוה", "שוכר", "והוה", "משכיר"]
def paragraph16 : List String := ["אמרו", "מהו", "למיגר", "מיניה", "כל", "היכא", "דלא", "מצי", "מסליק", "ליה", "לא", "תיבעי", "לך", "דלא", "אגרינא", "כי", "תיבעי", "היכא", "דמצי", "מסליק", "ליה"]
def paragraph17 : List String := ["מאי", "כיון", "דמצי", "מסליק", "אגרינא", "או", "דילמא", "השתא", "מיהא", "הא", "לא", "סלקיה"]
def paragraph18 : List String := ["אמר", "להן", "ריש", "לקיש", "נשכור", "ולכשנגיע", "אצל", "רבותינו", "שבדרום", "נשאל", "להן", "אתו", "שיילו", "לר'", "אפס", "אמר", "להן", "יפה", "עשיתם", "ששכרתם"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17 ++ paragraph18
abbrev mayRent (canRemove lenientInDoubt : Bool) := canRemove && lenientInDoubt

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 47).take 3 = ["ריש", "לקיש", "נשכור"]) else
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 1).take 3 = ["ותלמידי", "דרבי", "חנינא"]) else
  if p = «rabbi-aphes» then decide ((words.drop 58).take 2 = ["לר'", "אפס"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabbi-aphes» = true ∧
     (words.drop 22).take 5 = ["לא", "תיבעי", "לך", "דלא", "אגרינא"]) ∧
    (mayRent false l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabbi-aphes» = true ∧
     (words.drop 62).take 3 = ["יפה", "עשיתם", "ששכרתם"]) ∧
    (mayRent true true = true ∧ mayRent c false = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.RentingFromTheInnLandlord
