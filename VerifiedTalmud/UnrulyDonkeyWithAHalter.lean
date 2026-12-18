import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 52a:1. May a donkey with bad habits go out on Shabbat with a halter? The flags mark an unruly donkey and a halter. Your father said in the name of Shmuel (shmuel-(amora)): the halakha follows Ḥananya, who permits it. The flag marks the ruling as Ḥananya’s. -/
namespace Talmud.UnrulyDonkeyWithAHalter
open Catalog

def words : List String := ["דאיתותב", "דעתיה", "א\"ל", "חמור", "שעסקיו", "רעים", "כגון", "זה", "מהו", "לצאת", "בפרומביא", "בשבת", "א\"ל", "הכי", "אמר", "אבוך", "משמיה", "דשמואל", "הלכה", "כחנניא"]

abbrev mayGoOut (unruly halter : Bool) : Bool := !halter || unruly
abbrev rulesLike (p : Person) (hananya : Bool) : Bool := decide (p = «shmuel-(amora)») && hananya

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 16).take 2 = ["משמיה", "דשמואל"]) else
  false

def previous51b18 : List String := ["לוי", "בריה", "דרב", "הונא", "בר", "חייא", "ורבה", "בר", "רב", "הונא", "הוו", "קאזלי", "באורחא", "קדמיה", "חמרא", "דלוי", "לחמרא", "דרבה", "בר", "רב", "הונא", "חלש", "דעתיה", "דרבה", "בר", "רב", "הונא", "אמר", "אימא", "ליה", "מילתא", "כי", "היכי"]

def participant (p : Person) : Bool :=
  if p = «hananyah» then decide ((words.drop 19).take 1 = ["כחנניא"]) else
  if p = «rav-huna-b-chiya» then decide ((previous51b18.drop 2).take 4 = ["דרב", "הונא", "בר", "חייא"] ∧ (words.drop 15).take 1 = ["אבוך"]) else
  if p = «rabbah-b-rav-huna» then decide ((previous51b18.drop 6).take 4 = ["ורבה", "בר", "רב", "הונא"] ∧ (words.drop 13).take 2 = ["הכי", "אמר"]) else
  if p = «levi-b-rav-huna-b-rav-chiya» then decide ((previous51b18.drop 0).take 6 = ["לוי", "בריה", "דרב", "הונא", "בר", "חייא"] ∧ (words.drop 3).take 3 = ["חמור", "שעסקיו", "רעים"]) else
  false

theorem textualCase (h : Bool) :
    (participant «hananyah» = true ∧
     participant «rav-huna-b-chiya» = true ∧
     participant «rabbah-b-rav-huna» = true ∧
     participant «levi-b-rav-huna-b-rav-chiya» = true) ∧
    ((inPassage «shmuel-(amora)» = true ∧
     (words.drop 3).take 9 = ["חמור", "שעסקיו", "רעים", "כגון", "זה", "מהו", "לצאת", "בפרומביא", "בשבת"]) ∧
    (mayGoOut true h = true ∧ mayGoOut false true = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (h : Bool) :
    (participant «hananyah» = true ∧
     participant «rav-huna-b-chiya» = true ∧
     participant «rabbah-b-rav-huna» = true ∧
     participant «levi-b-rav-huna-b-rav-chiya» = true) ∧
    ((inPassage «shmuel-(amora)» = true ∧
     (words.drop 13).take 7 = ["הכי", "אמר", "אבוך", "משמיה", "דשמואל", "הלכה", "כחנניא"]) ∧
    (rulesLike «shmuel-(amora)» h = h)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.UnrulyDonkeyWithAHalter
