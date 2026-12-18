import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 18a:11–13. Reason 1 is the concern for wringing, which reaches only items that can be wrung. Rav Yosef answers by extending the decree to the rest. Reason 2 is the concern that one will delay immersion until the Festival, supported by a baraita. Rav Beivai, who states it, is not linked because of namesakes. -/
namespace Talmud.ImmersingVesselsOnFestival
open Catalog

def paragraph11 : List String := ["רב", "יוסף", "אמר", "גזרה", "משום", "סחיטה"]
def paragraph12 : List String := ["אמר", "ליה", "אביי", "תינח", "כלים", "דבני", "סחיטה", "נינהו", "כלים", "דלאו", "בני", "סחיטה", "נינהו", "מאי", "איכא", "למימר", "א\"ל", "גזרה", "הני", "אטו", "הני", "איתיביה", "כל", "הני", "תיובתא", "ושני", "ליה", "כדשנינן"]
def paragraph13 : List String := ["רב", "ביבי", "אמר", "גזרה", "שמא", "ישהא", "תניא", "כוותיה", "דרב", "ביבי", "כלי", "שנטמא", "מערב", "יום", "טוב", "אין", "מטבילין", "אותו", "ביום", "טוב", "גזרה", "שמא", "ישהא"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev decreeApplies (reason : Nat) (wringable : Bool) : Bool := reason == 2 || wringable

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 0).take 6 = ["רב", "יוסף", "אמר", "גזרה", "משום", "סחיטה"]) else
  if p = «abaye» then decide ((words.drop 6).take 4 = ["אמר", "ליה", "אביי", "תינח"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rav-bivi» then decide ((paragraph13.drop 0).take 4 = ["רב", "ביבי", "אמר", "גזרה"]) else
  false

theorem textualCase  :
    (participant «rav-bivi» = true) ∧
    ((inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 3).take 3 = ["גזרה", "משום", "סחיטה"]) ∧
    (decreeApplies 1 true = true ∧ decreeApplies 1 false = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (participant «rav-bivi» = true) ∧
    ((inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 37).take 3 = ["גזרה", "שמא", "ישהא"]) ∧
    (decreeApplies 2 true = true ∧ decreeApplies 2 false = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ImmersingVesselsOnFestival
