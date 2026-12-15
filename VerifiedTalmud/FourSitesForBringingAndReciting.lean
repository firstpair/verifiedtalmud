import VerifiedTalmud.Catalog
/-! 84b:17–21. Under Reish Lakish record bringing first and recitation second. The roof cases distinguish a cave from a house. Open means perforated. Use the aligned explanation of nourishment through wood. -/
namespace Talmud.FourSitesForBringingAndReciting
open Catalog

def paragraph17 : List String := ["תני", "חדא", "שבגג", "ושבחורבה", "שבעציץ", "ושבספינה", "מביא", "וקורא", "ותניא", "אידך", "מביא", "ואינו", "קורא"]
def paragraph18 : List String := ["בשלמא", "ריש", "לקיש", "גג", "אגג", "לא", "קשיא", "הא", "בגג", "דמערה", "הא", "בגג", "דבית"]
def paragraph19 : List String := ["חורבה", "אחורבה", "לא", "קשיא", "כאן", "בחורבה", "עבודה", "כאן", "בחורבה", "שאינה", "עבודה"]
def paragraph20 : List String := ["עציץ", "אעציץ", "לא", "קשיא", "כאן", "בנקובה", "כאן", "בשאינו", "נקובה"]
def paragraph21 : List String := ["ספינה", "אספינה", "לא", "קשיא", "כאן", "בספינה", "של", "עץ", "כאן", "בספינה", "של", "חרס"]

def words : List String := paragraph17 ++ paragraph18 ++ paragraph19 ++ paragraph20 ++ paragraph21
inductive Site where | cave | house | tilled | untilled | openPot | closedPot | wood | clay deriving DecidableEq
def recite : Site → Bool
  | .cave | .tilled | .openPot | .wood => true
  | _ => false
abbrev verdict (s : Site) := (true, recite s)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 14).take 2 = ["ריש", "לקיש"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 6).take 7 = ["מביא", "וקורא", "ותניא", "אידך", "מביא", "ואינו", "קורא"] ∧
     (words.drop 20).take 6 = ["הא", "בגג", "דמערה", "הא", "בגג", "דבית"] ∧
     (words.drop 30).take 7 = ["כאן", "בחורבה", "עבודה", "כאן", "בחורבה", "שאינה", "עבודה"]) ∧
    (verdict .cave = verdict .tilled ∧ verdict .house = verdict .untilled ∧ verdict .cave = (true,true) ∧ verdict .house = (true,false)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 41).take 5 = ["כאן", "בנקובה", "כאן", "בשאינו", "נקובה"] ∧
     (words.drop 50).take 8 = ["כאן", "בספינה", "של", "עץ", "כאן", "בספינה", "של", "חרס"]) ∧
    (verdict .openPot = verdict .wood ∧ verdict .closedPot = verdict .clay ∧ verdict .wood ≠ verdict .clay) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FourSitesForBringingAndReciting
