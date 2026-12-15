import VerifiedTalmud.Catalog
/-! 52a:1. May a donkey with bad habits go out on Shabbat with a halter? The flags mark an unruly donkey and a halter. Your father said in the name of Shmuel (shmuel-(amora)): the halakha follows Ḥananya, who permits it. Ḥananya is left unnamed: several catalog entries could be meant. The flag marks the ruling as Ḥananya’s. -/
namespace Talmud.UnrulyDonkeyWithAHalter
open Catalog

def words : List String := ["דאיתותב", "דעתיה", "א\"ל", "חמור", "שעסקיו", "רעים", "כגון", "זה", "מהו", "לצאת", "בפרומביא", "בשבת", "א\"ל", "הכי", "אמר", "אבוך", "משמיה", "דשמואל", "הלכה", "כחנניא"]

abbrev mayGoOut (unruly halter : Bool) : Bool := !halter || unruly
abbrev rulesLike (p : Person) (hananya : Bool) : Bool := decide (p = «shmuel-(amora)») && hananya

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 16).take 2 = ["משמיה", "דשמואל"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 3).take 9 = ["חמור", "שעסקיו", "רעים", "כגון", "זה", "מהו", "לצאת", "בפרומביא", "בשבת"]) ∧
    (mayGoOut true h = true ∧ mayGoOut false true = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (h : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 13).take 7 = ["הכי", "אמר", "אבוך", "משמיה", "דשמואל", "הלכה", "כחנניא"]) ∧
    (rulesLike «shmuel-(amora)» h = h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.UnrulyDonkeyWithAHalter
