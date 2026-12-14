import VerifiedTalmud.Catalog
/-! 75a:15–16. His first claim exempted him from everything, so his later statement is not an admission of a fine; the first flag marks such a denial, the second witnesses who then came. Rabban Gamliel too was exempting himself from everything, so the answer Rav Huna did not give Rav Ḥisda was available; without the denial there is no liability. -/
namespace Talmud.DeniedEverythingThenWitnessesCame
open Catalog

def paragraph15 : List String := ["אבל", "אמר", "לא", "גנבתי", "ובאו", "עדים", "שגנב", "וחזר", "ואמר", "טבחתי", "ומכרתי", "ובאו", "עדים", "שטבח", "ומכר", "חייב", "שהרי", "פטר", "עצמו", "מכלום"]
def paragraph16 : List String := ["אמר", "רבא", "[קפחתי]", "לסבי", "דבי", "רב", "דהא", "רבן", "גמליאל", "פוטר", "עצמו", "מכלום", "הוה", "וקאמר", "ליה", "רב", "חסדא", "לרב", "הונא", "ולא", "קא", "משני", "ליה"]

def words : List String := paragraph15 ++ paragraph16
abbrev liableForFine (deniedEverything witnessesAfter : Bool) := deniedEverything && witnessesAfter

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 21).take 1 = ["רבא"]) else
  if p = «rav-chisda» then decide ((words.drop 36).take 1 = ["חסדא"]) else
  if p = «rav-huna» then decide ((words.drop 38).take 1 = ["הונא"]) else
  if p = «rabban-gamliel» then decide ((words.drop 27).take 2 = ["רבן", "גמליאל"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rabban-gamliel» = true ∧
     (words.drop 16).take 4 = ["שהרי", "פטר", "עצמו", "מכלום"]) ∧
    (liableForFine true true = true ∧ liableForFine true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rabban-gamliel» = true ∧
     (words.drop 26).take 7 = ["דהא", "רבן", "גמליאל", "פוטר", "עצמו", "מכלום", "הוה"]) ∧
    (liableForFine false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DeniedEverythingThenWitnessesCame
