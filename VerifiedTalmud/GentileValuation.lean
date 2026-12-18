import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 62a:1–7. The flag says whether the verse excludes gentiles from being valuated rather than from valuating. An adult gentile’s vow holds even when he cannot articulate it. -/
namespace Talmud.GentileValuation
open Catalog

def paragraph1 : List String := ["יכול", "לא", "יהו", "נזירין", "ת\"ל", "איש", "האיתמר", "א\"ר", "יוחנן", "הלכה", "היא", "בנזיר"]
def paragraph2 : List String := ["אי", "הכי", "(ויקרא", "כז,", "ב)", "איש", "כי", "יפליא", "נדר", "בערכך", "בערכין", "למה", "לי", "מכדי", "האיתקש", "ערכין", "לנדרים", "דאמר", "קרא", "איש", "כי", "יפליא", "נדר", "בערכך", "והתניא", "גבי", "נדרים", "איש", "מה", "ת\"ל", "(ויקרא", "כב,", "ד)", "איש", "איש", "לרבות", "את", "העובדי", "כוכבים", "שהן", "נודרים", "נדרים", "ונדבות", "כישראל"]
def paragraph3 : List String := ["איש", "כי", "יפליא", "בערכין", "למה", "לי", "אלא", "האי", "איש", "מיבעי", "ליה", "לאיתויי", "מופלא", "סמוך", "לאיש"]
def paragraph4 : List String := ["הניחא", "למ\"ד", "מופלא", "סמוך", "לאיש", "דאורייתא", "אלא", "למ\"ד", "דרבנן", "איש", "כי", "יפליא", "למה", "לי", "לאיתויי", "מופלא", "סמוך", "לאיש", "דעובד", "כוכבים"]
def paragraph5 : List String := ["הניחא", "למאן", "דאמר", "בני", "ישראל", "נערכין", "ואין", "העובדי", "כוכבים", "נערכין", "יכול", "לא", "יהו", "מעריכין", "תלמוד", "לומר", "איש", "שפיר"]
def paragraph6 : List String := ["אלא", "למ\"ד", "בני", "ישראל", "מעריכין", "ואין", "העובדי", "כוכבים", "מעריכין", "יכול", "לא", "יהו", "נערכין", "תלמוד", "לומר", "איש", "אפי'", "תינוק", "בן", "חדש", "בר", "עירוכי", "הוא", "כי", "יפליא", "למה", "לי"]
def paragraph7 : List String := ["א\"ר", "אדא", "בר", "אהבה", "לאיתויי", "עובד", "כוכבים", "גדול", "דאע\"ג", "דגדול", "הוא", "אינו", "יודע", "להפלות"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7
abbrev gentileValuated2250 (israelOnlyValuated : Bool) := !israelOnlyValuated
abbrev gentileValuates2250 (israelOnlyValuated : Bool) := israelOnlyValuated
abbrev vowValid2250 (adult _articulate : Bool) := adult

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 7).take 2 = ["א\"ר", "יוחנן"]) else
  if p = «rav-adda-bar-ahava-unspecified» then decide ((words.drop 136).take 4 = ["א\"ר", "אדא", "בר", "אהבה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-adda-bar-ahava-unspecified» = true ∧
     (words.drop 91).take 10 = ["הניחא", "למאן", "דאמר", "בני", "ישראל", "נערכין", "ואין", "העובדי", "כוכבים", "נערכין"]) ∧
    (gentileValuated2250 true = false ∧ gentileValuates2250 true = true ∧ gentileValuated2250 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-adda-bar-ahava-unspecified» = true ∧
     (words.drop 140).take 10 = ["לאיתויי", "עובד", "כוכבים", "גדול", "דאע\"ג", "דגדול", "הוא", "אינו", "יודע", "להפלות"]) ∧
    (vowValid2250 true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GentileValuation
