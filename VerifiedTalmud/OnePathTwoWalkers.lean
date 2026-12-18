import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 23a:12–14. Both ate the offering; the second flag marks eating for gluttony. Rabba bar bar Ḥana reports the parable. The verse speaks of one path. The first flag marks one and the same act, the second differing intentions. Wife and sister are two acts; Lot and his daughters shared one act, they for a commandment and he for a transgression. -/
namespace Talmud.OnePathTwoWalkers
open Catalog

def paragraph12 : List String := ["אמר", "רבה", "בר", "בר", "חנה", "אמר", "רבי", "יוחנן", "מאי", "דכתיב", "(הושע", "יד,", "י)", "כי", "ישרים", "דרכי", "ה'", "וצדיקים", "ילכו", "בם", "ופושעים", "יכשלו", "בם", "משל", "לשני", "בני", "אדם", "שצלו", "את", "פסחיהן", "אחד", "אכלו", "לשום", "מצוה", "ואחד", "אכלו", "לשום", "אכילה", "גסה", "זה", "שאכלו", "לשום", "מצוה", "וצדיקים", "ילכו", "בם", "וזה", "שאכלו", "לשום", "אכילה", "גסה", "ופושעים", "יכשלו", "בם"]
def paragraph13 : List String := ["אמר", "ליה", "ר\"ל", "האי", "רשע", "קרית", "ליה", "נהי", "דלא", "קא", "עביד", "מצוה", "מן", "המובחר", "פסח", "מיהא", "קא", "עביד", "אלא", "משל", "לשני", "בני", "אדם", "זה", "אשתו", "ואחותו", "עמו", "וזה", "אשתו", "ואחותו", "עמו", "לזה", "נזדמנה", "לו", "אשתו", "ולזה", "נזדמנה", "לו", "אחותו", "זה", "שנזדמנה", "לו", "אשתו", "צדיקים", "ילכו", "בם", "וזה", "שנזדמנה", "לו", "אחותו", "ופושעים", "יכשלו", "בם"]
def paragraph14 : List String := ["מי", "דמי", "אנן", "קאמרינן", "חדא", "דרך", "הכא", "שני", "דרכים", "אלא", "משל", "ללוט", "ושתי", "בנותיו", "עמו", "הן", "שנתכוונו", "לשם", "מצוה", "וצדיקים", "ילכו", "בם", "הוא", "שנתכוין", "לשם", "עבירה", "ופושעים", "יכשלו", "בם"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev stumbles (ateOffering forGluttony : Bool) := ateOffering && forGluttony
abbrev fitsVerse (sameAct intentsDiffer : Bool) := sameAct && intentsDiffer

def inPassage (p : Person) : Bool :=
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 0).take 8 = ["אמר", "רבה", "בר", "בר", "חנה", "אמר", "רבי", "יוחנן"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 5).take 5 = ["אמר", "רבי", "יוחנן", "מאי", "דכתיב"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((paragraph13.drop 2).take 1 = ["ר\"ל"]) else
  if p = «lot» then decide ((paragraph14.drop 11).take 1 = ["ללוט"]) else
  if p = «daughters-of-lot» then decide ((paragraph14.drop 12).take 2 = ["ושתי", "בנותיו"]) else
  false

theorem textualCase (g : Bool) :
    (participant «rabbi-shimon-b-lakish» = true ∧
     participant «lot» = true ∧
     participant «daughters-of-lot» = true) ∧
    ((inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 30).take 9 = ["אחד", "אכלו", "לשום", "מצוה", "ואחד", "אכלו", "לשום", "אכילה", "גסה"]) ∧
    (stumbles true false = false ∧ stumbles true true = true ∧ stumbles false g = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (i : Bool) :
    (participant «rabbi-shimon-b-lakish» = true ∧
     participant «lot» = true ∧
     participant «daughters-of-lot» = true) ∧
    ((inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 109).take 7 = ["אנן", "קאמרינן", "חדא", "דרך", "הכא", "שני", "דרכים"]) ∧
    (fitsVerse false i = false ∧ fitsVerse true true = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.OnePathTwoWalkers
