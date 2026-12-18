import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.AmenMajority
open Catalog

/- SOURCE: Berakhot 47a:7.
MODELING: Compare the last responder's completion with Hisda's majority test. Count each responder once in a positive group. -/

def majority (p : Person) (done : Nat) (pending : Nat) := p=«rav-chisda» ∧ pending<done

def allFinished (p : Person) (pending : Nat) := p=«rabbah-bar-bar-chanah» ∧ pending=0

def attribution7 : List String := ["רבה", "בר", "בר", "חנה", "הוה", "עסיק", "ליה", "לבריה", "בי", "רב", "שמואל", "בר", "רב", "קטינא", "קדים", "ויתיב", "וקמתני", "ליה", "לבריה", "אין", "הבוצע", "רשאי", "לבצוע", "עד", "שיכלה", "אמן", "מפי", "העונים", "רב", "חסדא", "אמר", "מפי", "רוב", "העונים"]

def participant (p : Person) : Bool :=
  if p = «rav-shmuel-bar-rav-ketina» then decide ((attribution7.drop 9).take 5 = ["רב", "שמואל", "בר", "רב", "קטינא"]) else
  if p = «rav-ketina» then decide ((attribution7.drop 12).take 2 = ["רב", "קטינא"]) else
  false

theorem earlierStart (done : Nat) (pending : Nat) : (participant «rav-shmuel-bar-rav-ketina» = true ∧
     participant «rav-ketina» = true) ∧
    (majority «rav-chisda» done pending ∧ ¬allFinished «rabbah-bar-bar-chanah» pending ↔ 0<pending ∧ 2*pending<done+pending) := by
  refine ⟨by decide, ?_⟩
  unfold majority allFinished at *
  grind

theorem smallestPossibleGroup (done : Nat) (pending : Nat) (total : Nat) : (participant «rav-shmuel-bar-rav-ketina» = true ∧
     participant «rav-ketina» = true) ∧
    (total=done+pending → majority «rav-chisda» done pending → ¬allFinished «rabbah-bar-bar-chanah» pending → 3≤total) := by
  refine ⟨by decide, ?_⟩
  unfold majority allFinished at *
  grind

end Talmud.AmenMajority
