import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 21a:11. Number the hours of the day as Rabban Gamliel does. Each limit includes the whole of its hour. Take an hour after the limit for ordinary food but within the limit for teruma. -/
namespace Talmud.GamlielFifthHour
open Catalog

def words : List String := ["אמר", "רבה", "בר", "עולא", "מתניתין", "רבן", "גמליאל", "היא", "דתנן", "רבן", "גמליאל", "אומר", "חולין", "נאכלין", "כל", "ארבע", "תרומה", "כל", "חמש", "ושורפין", "בתחלת", "שש", "והכי", "קאמר", "כל", "שעה", "שמותר", "לאכול", "כהן", "בתרומה", "ישראל", "מאכיל", "חולין", "לבהמה", "לחיה", "ולעופות"]

def inPassage (p : Person) : Bool :=
  if p = «rabban-gamliel» then decide ((words.drop 6).take 1 = ["גמליאל"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbah-bar-ulla» then decide ((words.drop 1).take 3 = ["רבה", "בר", "עולא"]) else
  false

theorem textualCase (h t : Nat) :
    (participant «rabbah-bar-ulla» = true) ∧
    ((inPassage «rabban-gamliel» = true ∧
     (words.drop 12).take 10 = ["חולין", "נאכלין", "כל", "ארבע", "תרומה", "כל", "חמש", "ושורפין", "בתחלת", "שש"]) ∧
    (h = 4 → t = 5 → t - h = 1 ∧ t < 6)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (x : Nat) :
    (participant «rabbah-bar-ulla» = true) ∧
    ((inPassage «rabban-gamliel» = true ∧
     (words.drop 24).take 12 = ["כל", "שעה", "שמותר", "לאכול", "כהן", "בתרומה", "ישראל", "מאכיל", "חולין", "לבהמה", "לחיה", "ולעופות"]) ∧
    (4 < x → x ≤ 5 → x = 5)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

end Talmud.GamlielFifthHour
