import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 105b:3–4. The flags mark a judge who borrows and one who has things to lend in turn. Only a judge who borrows without lending is disqualified, as though he took pay. The flags mark a wealthy judge and his borrowing. Rava borrowed to raise the household’s standing, not out of need. -/
namespace Talmud.JudgeWhoBorrows
open Catalog

def paragraph3 : List String := ["אמר", "רבה", "בר", "רב", "שילא", "האי", "דיינא", "דשאיל", "שאילתא", "פסול", "למידן", "דינא", "ולא", "אמרן", "אלא", "דלית", "ליה", "לאושולי", "אבל", "אית", "ליה", "לאושולי", "לית", "לן", "בה"]
def paragraph4 : List String := ["איני", "והא", "רבא", "שאיל", "שאילתא", "מדבי", "בר", "מריון", "אע\"ג", "דלא", "שיילי", "מיניה", "התם", "לאחשובינהו", "הוא", "דבעי"]

def words : List String := paragraph3 ++ paragraph4
abbrev disqualified (borrows hasToLend : Bool) := borrows && !hasToLend
abbrev honorsLender (wealthy borrows : Bool) := wealthy && borrows

def inPassage (p : Person) : Bool :=
  if p = «rabba-bar-sheila» then decide ((words.drop 0).take 5 = ["אמר", "רבה", "בר", "רב", "שילא"]) else
  if p = «rava» then decide ((words.drop 27).take 1 = ["רבא"]) else
  false


def participant (p : Person) : Bool :=
  if p = «bar-maryon-ketubot-105b» then decide ((paragraph4.drop 6).take 2 = ["בר", "מריון"]) else
  false

theorem textualCase (h : Bool) :
    (participant «bar-maryon-ketubot-105b» = true) ∧
    ((inPassage «rabba-bar-sheila» = true ∧
     inPassage «rava» = true ∧
     (words.drop 12).take 6 = ["ולא", "אמרן", "אלא", "דלית", "ליה", "לאושולי"]) ∧
    (disqualified true false = true ∧ disqualified true true = false ∧ disqualified false h = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (b : Bool) :
    (participant «bar-maryon-ketubot-105b» = true) ∧
    ((inPassage «rabba-bar-sheila» = true ∧
     inPassage «rava» = true ∧
     (words.drop 37).take 4 = ["התם", "לאחשובינהו", "הוא", "דבעי"]) ∧
    (honorsLender true true = true ∧ honorsLender false b = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.JudgeWhoBorrows
