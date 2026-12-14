import VerifiedTalmud.Catalog
/-! 47b:17–18. The flags mark a designated grave and Abaye’s derivation. “There” and “there” link the grave to the heifer whose neck is broken, which is forbidden once designated. The flags mark designation and actual use for the dead. Rava links “there” to idolatry, which is forbidden only by worship, so designation alone forbids nothing. -/
namespace Talmud.GraveForbiddenByDesignation
open Catalog

def paragraph17 : List String := ["מאי", "טעמא", "דאביי", "גמר", "(במדבר", "כ,", "א)", "שם", "(דברים", "כא,", "ד)", "שם", "מעגלה", "ערופה", "מה", "עגלה", "ערופה", "בהזמנה", "מיתסרא", "האי", "נמי", "בהזמנה", "מיתסרא"]
def paragraph18 : List String := ["ורבא", "גמר", "(דברים", "יב,", "ב)", "שם", "שם", "מעבודת", "כוכבים", "מה", "עבודת", "כוכבים", "בהזמנה", "לא", "מיתסרא", "אף", "הכא", "נמי", "בהזמנה", "לא", "מיתסרא"]

def words : List String := paragraph17 ++ paragraph18
abbrev forbiddenAbaye (designated abayeView : Bool) := designated && abayeView
abbrev forbiddenRava (designated usedForDead : Bool) := usedForDead

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 2).take 1 = ["דאביי"]) else
  if p = «rava» then decide ((words.drop 23).take 1 = ["ורבא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 14).take 5 = ["מה", "עגלה", "ערופה", "בהזמנה", "מיתסרא"]) ∧
    (forbiddenAbaye true true = true ∧ forbiddenAbaye false a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (d : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 32).take 6 = ["מה", "עבודת", "כוכבים", "בהזמנה", "לא", "מיתסרא"]) ∧
    (forbiddenRava true false = false ∧ forbiddenRava d true = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.GraveForbiddenByDesignation
