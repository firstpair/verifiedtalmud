import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 25a:13–15. View 1 is the explanation given here, a wager on whose pigeon comes first; view 2 is his, one who lures pigeons. The second flag marks a taking forbidden only for the sake of peace, which does not make a robber by law. -/
namespace Talmud.PigeonFlyersTwoReadings
open Catalog

def paragraph13 : List String := ["ומפריחי", "יונים:", "מאי", "מפריחי", "יונים", "הכא", "תרגומה", "אי", "תקדמיה", "יונך", "ליון", "רבי", "חמא", "בר", "אושעיא", "אמר", "ארא"]
def paragraph14 : List String := ["מאן", "דאמר", "אי", "תקדמיה", "יונך", "ליון", "מ\"ט", "לא", "אמר", "ארא"]
def paragraph15 : List String := ["אמר", "לך", "ארא", "מפני", "דרכי", "שלום", "בעלמא"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15
abbrev meant (view : Nat) (bets lures : Bool) := if view = 1 then bets else lures
abbrev robberByLaw (takesFromOthers peaceOnly : Bool) := takesFromOthers && !peaceOnly

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hama-b-oshaya» then decide ((words.drop 12).take 3 = ["חמא", "בר", "אושעיא"]) else
  false

theorem textualCase (b l : Bool) :
    (inPassage «rabbi-hama-b-oshaya» = true ∧
     (words.drop 11).take 6 = ["רבי", "חמא", "בר", "אושעיא", "אמר", "ארא"]) ∧
    (meant 2 b l = true ↔ l = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases l <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-hama-b-oshaya» = true ∧
     (words.drop 29).take 5 = ["ארא", "מפני", "דרכי", "שלום", "בעלמא"]) ∧
    (robberByLaw t true = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.PigeonFlyersTwoReadings
