import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 44b:14–15. The first flag marks the declaration; the second marks consecration for idolatry, which does not exist. The text reads Rabba bar Ulla (רבה בר עולא). The first flag marks that the bathhouse became forbidden; the second marks that it still served as the idol’s adornment. -/
namespace Talmud.BathhouseAsAdornmentForAphrodite
open Catalog

def paragraph14 : List String := ["רבה", "בר", "עולא", "אמר", "גנובתה", "מהכא", "דקאמר", "ליה", "אין", "אומרין", "נעשה", "מרחץ", "נוי", "לאפרודיטי", "אלא", "נעשה", "אפרודיטי", "נוי", "למרחץ", "וכי", "אמר", "נעשה", "מרחץ", "לאפרודיטי", "נוי", "מאי", "הוי", "והתניא", "האומר", "בית", "זה", "לעבודת", "כוכבים", "כוס", "זה", "לעבודת", "כוכבים", "לא", "אמר", "כלום", "שאין", "הקדש", "לעבודת", "כוכבים"]
def paragraph15 : List String := ["ואני", "אומר", "אינה", "גנובה", "נהי", "דאיתסורי", "לא", "מיתסרא", "נוי", "מיהא", "איכא:"]

def words : List String := paragraph14 ++ paragraph15
abbrev designationForbids (houseForIdol consecrationForIdol : Bool) := houseForIdol && consecrationForIdol
abbrev adornmentRemains (forbidden adornment : Bool) := !forbidden && adornment

def inPassage (p : Person) : Bool :=
  if p = «rabbah-bar-ulla» then decide ((words.drop 0).take 4 = ["רבה", "בר", "עולא", "אמר"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbah-bar-ulla» = true ∧
     (words.drop 37).take 6 = ["לא", "אמר", "כלום", "שאין", "הקדש", "לעבודת"]) ∧
    (designationForbids h false = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbah-bar-ulla» = true ∧
     (words.drop 48).take 6 = ["נהי", "דאיתסורי", "לא", "מיתסרא", "נוי", "מיהא"]) ∧
    (adornmentRemains false a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.BathhouseAsAdornmentForAphrodite
