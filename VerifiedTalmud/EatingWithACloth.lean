import VerifiedTalmud.Catalog
/-! 107a:11–14. The first flag says the food is at least an egg-bulk, the second that he holds it in a cloth. With less than an egg-bulk he took it in a cloth and ate outside the sukka. Rabbi Tzadok is left unnamed: the catalog’s two Rabbi Tzadok entries are identical. An egg-bulk needs a sukka and a blessing whether or not a cloth is used; the mishna therefore proves nothing about washing. -/
namespace Talmud.EatingWithACloth
open Catalog

def paragraph11 : List String := ["איבעיא", "להו", "מהו", "לאכול", "במפה", "מי", "חיישינן", "דלמא", "נגע", "או", "לא"]
def paragraph12 : List String := ["ת\"ש", "וכשנתנו", "לו", "לרבי", "צדוק", "אוכל", "פחות", "מכביצה", "נוטלו", "במפה", "ואוכלו", "חוץ", "לסוכה", "ואין", "מברך", "אחריו", "מאי", "לאו", "הא", "כביצה", "בעי", "נטילת", "ידים"]
def paragraph13 : List String := ["דלמא", "הא", "כביצה", "בעי", "סוכה", "ובעי", "ברכה"]
def paragraph14 : List String := ["תא", "שמע", "דשמואל", "אשכחיה", "לרב", "דקאכיל", "במפה", "אמר", "ליה"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14
abbrev needsSukka (atLeastEgg withCloth : Bool) : Bool := atLeastEgg

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 43).take 2 = ["דשמואל", "אשכחיה"]) else
  if p = «rav» then decide ((words.drop 44).take 2 = ["אשכחיה", "לרב"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav» = true ∧
     (words.drop 16).take 8 = ["אוכל", "פחות", "מכביצה", "נוטלו", "במפה", "ואוכלו", "חוץ", "לסוכה"]) ∧
    (needsSukka false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav» = true ∧
     (words.drop 35).take 6 = ["הא", "כביצה", "בעי", "סוכה", "ובעי", "ברכה"]) ∧
    (needsSukka true c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.EatingWithACloth
