import VerifiedTalmud.Catalog
/-! 74a:6–8. View 1 is Rav’s: up to two lacking actions of any kind. View 2 is Shmuel’s: any number done by human hands, but none that depend on Heaven. The two counts are of human and of heavenly actions. Drying, threshing and winnowing make three lacking actions; once the grain has dried in the sun two remain. For Shmuel the next paragraph treats winnowing as possible by sieve, so it counts as human. -/
namespace Talmud.ActionsLackingBeforeThePrice
open Catalog

def paragraph6 : List String := ["היה", "הוא", "תחלה", "לקוצרים:", "אמר", "רב", "מחוסר", "שתים", "פוסק", "שלש", "אינו", "פוסק", "ושמואל", "אמר", "בידי", "אדם", "אפילו", "מאה", "פוסק", "בידי", "שמים", "אפי'", "אחת", "אינו", "פוסק"]
def paragraph7 : List String := ["תנן", "פוסק", "עמו", "על", "הגדיש", "והא", "מחוסר", "משדא", "בחמה", "למיבש", "ולמידש", "ומידרא", "כגון", "דשדא", "בחמה", "ויבש"]
def paragraph8 : List String := ["ולשמואל", "דאמר", "בידי", "שמים", "אפי'", "אחת", "אינו", "פוסק", "והא", "מחוסר", "מידרא", "דבידי", "שמים", "היא", "אפשר", "בנפוותא:"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev mayFix (view human heaven : Nat) : Bool := if view == 1 then decide (human + heaven ≤ 2) else heaven == 0

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 4).take 4 = ["אמר", "רב", "מחוסר", "שתים"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 12).take 4 = ["ושמואל", "אמר", "בידי", "אדם"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 6).take 6 = ["מחוסר", "שתים", "פוסק", "שלש", "אינו", "פוסק"] ∧
     (words.drop 14).take 5 = ["בידי", "אדם", "אפילו", "מאה", "פוסק"]) ∧
    (mayFix 1 2 0 = true ∧ mayFix 1 3 0 = false ∧ mayFix 2 100 0 = true ∧ mayFix 2 0 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 37).take 4 = ["כגון", "דשדא", "בחמה", "ויבש"]) ∧
    (mayFix 1 3 0 = false ∧ mayFix 1 (3 - 1) 0 = true ∧ mayFix 2 2 0 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ActionsLackingBeforeThePrice
