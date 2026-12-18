import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 7b:2. Rabbi Hama bar Rabbi Hanina likens it to the day heaven and earth were created. The flags mark the singular “I created it” and its reading as rain. The singular points to the rain and its yield, not to heaven and earth. -/
namespace Talmud.TheDayOfRainLikeCreation
open Catalog

def words : List String := ["אמר", "רבי", "חמא", "בר'", "חנינא", "גדול", "יום", "הגשמים", "כיום", "שנבראו", "שמים", "וארץ", "שנאמר", "(ישעיהו", "מה,", "ח)", "הרעיפו", "שמים", "ממעל", "ושחקים", "יזלו", "צדק", "תפתח", "ארץ", "ויפרו", "ישע", "וצדקה", "תצמיח", "יחד", "אני", "ה'", "בראתיו", "בראתים", "לא", "נאמר", "אלא", "בראתיו"]

abbrev sameCreationWord (singular rainMeant : Bool) := singular && rainMeant

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hama-b-r-hanina» then decide ((words.drop 2).take 1 = ["חמא"]) else
  false


def participant (p : Person) : Bool :=
  if p = «isaiah» then decide ((words.drop 13).take 3 = ["(ישעיהו", "מה,", "ח)"]) else
  false

theorem textualCase (r : Bool) :
    (participant «isaiah» = true) ∧
    ((inPassage «rabbi-hama-b-r-hanina» = true ∧
     (words.drop 5).take 7 = ["גדול", "יום", "הגשמים", "כיום", "שנבראו", "שמים", "וארץ"]) ∧
    (sameCreationWord true true = true ∧ sameCreationWord false r = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (s : Bool) :
    (participant «isaiah» = true) ∧
    ((inPassage «rabbi-hama-b-r-hanina» = true ∧
     (words.drop 31).take 1 = ["בראתיו"]) ∧
    (sameCreationWord s false = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TheDayOfRainLikeCreation
