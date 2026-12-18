import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 55a:2–3. With two additional offerings, Sabbath and New Moon, and no likening, there would be two separate soundings. Rava bar Shmuel is taken as the catalog’s Rabba bar Shmuel, a variant spelling. Abaye likens all new moons to one another; Rav Ashi finds the month with two heads, Rosh HaShana. With three additional offerings on one day, one sounding covers them. -/
namespace Talmud.NewMoonsLikenedForTrumpets
open Catalog

def paragraph2 : List String := ["מיתיבי", "דתני", "רבא", "בר", "שמואל", "יכול", "כשם", "שתוקעין", "על", "שבת", "בפני", "עצמו", "ועל", "ראש", "חדש", "בפני", "עצמו", "כך", "יהיו", "תוקעין", "על", "כל", "מוסף", "ומוסף", "ת\"ל", "(במדבר", "י,", "י)", "ובראשי", "חדשיכם", "תיובתא", "דרבי", "אחא", "תיובתא"]
def paragraph3 : List String := ["מאי", "תלמודא", "אמר", "אביי", "אמר", "קרא", "ובראשי", "חדשיכם", "הוקשו", "כל", "חדשים", "כולם", "זה", "לזה", "רב", "אשי", "אמר", "כתיב", "חדשכם", "וכתיב", "ובראשי", "ואיזה", "חדש", "שיש", "לו", "שני", "ראשים", "הוי", "אומר", "זה", "ר\"ה", "ואמר", "רחמנא", "חדשכם", "חד", "היא"]

def words : List String := paragraph2 ++ paragraph3
abbrev blastSets (additionalOfferings : Nat) (allLikened : Bool) : Nat := if allLikened then 1 else additionalOfferings

def inPassage (p : Person) : Bool :=
  if p = «rabbah-bar-shmuel» then decide ((words.drop 1).take 4 = ["דתני", "רבא", "בר", "שמואל"]) else
  if p = «abaye» then decide ((words.drop 36).take 2 = ["אמר", "אביי"]) else
  if p = «rav-ashi» then decide ((words.drop 48).take 3 = ["רב", "אשי", "אמר"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-aha-b-rabbi-hanina» then decide ((paragraph2.drop 31).take 2 = ["דרבי", "אחא"]) else
  false

theorem textualCase  :
    (participant «rabbi-aha-b-rabbi-hanina» = true) ∧
    ((inPassage «rabbah-bar-shmuel» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 5).take 12 = ["יכול", "כשם", "שתוקעין", "על", "שבת", "בפני", "עצמו", "ועל", "ראש", "חדש", "בפני", "עצמו"]) ∧
    (blastSets 2 false = 2)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (participant «rabbi-aha-b-rabbi-hanina» = true) ∧
    ((inPassage «rabbah-bar-shmuel» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 55).take 10 = ["ואיזה", "חדש", "שיש", "לו", "שני", "ראשים", "הוי", "אומר", "זה", "ר\"ה"]) ∧
    (blastSets 3 true = 1 ∧ blastSets 3 false = 3)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NewMoonsLikenedForTrumpets
