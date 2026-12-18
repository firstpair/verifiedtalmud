import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 87a:10–11. Portion 0 is teruma, portion 1 the breast and thigh of peace offerings; the flag says she eats on account of her son from a priest. The baraita taught by Rav Adda bar Ahava says that on returning to her father’s house she eats teruma but not breast and thigh; on account of her son she eats breast and thigh too. Rav Mordekhai brought the teaching to Rav Ashi, who asked how a case derived from “and a daughter” can exceed its source; the answer is that exclusions are written for the returning daughter and none for the son’s case, so on account of the son she returns even to breast and thigh. -/
namespace Talmud.BreastAndThighOnAccountOfHerSon
open Catalog

def paragraph10 : List String := ["אמר", "רב", "אדא", "בר", "אהבה", "תנא", "כשהיא", "חוזרת", "לבית", "אביה", "חוזרת", "לתרומה", "ואינה", "חוזרת", "לחזה", "ושוק", "בשביל", "בנה", "חוזרת", "אף", "לחזה", "ושוק"]
def paragraph11 : List String := ["אזל", "רב", "מרדכי", "אמרה", "לשמעתא", "קמיה", "דרב", "אשי", "אמר", "מהיכא", "קא", "מתרביא", "מובת", "מי", "עדיפא", "לה", "מינה", "התם", "כתיבי", "מיעוטי", "הכא", "לא", "כתיבי", "מיעוטי:"]

def words : List String := paragraph10 ++ paragraph11
abbrev returnsTo (portion : Nat) (onAccountOfSon : Bool) : Bool := portion = 0 || onAccountOfSon

def inPassage (p : Person) : Bool :=
  if p = «rav-mordekhai» then decide ((words.drop 22).take 3 = ["אזל", "רב", "מרדכי"]) else
  if p = «rav-ashi» then decide ((words.drop 27).take 3 = ["קמיה", "דרב", "אשי"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rav-adda-bar-ahava-unspecified» then decide ((paragraph10.drop 1).take 4 = ["רב", "אדא", "בר", "אהבה"]) else
  false

theorem textualCase  :
    (participant «rav-adda-bar-ahava-unspecified» = true) ∧
    ((inPassage «rav-mordekhai» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 10).take 6 = ["חוזרת", "לתרומה", "ואינה", "חוזרת", "לחזה", "ושוק"]) ∧
    (returnsTo 0 false = true ∧ returnsTo 1 false = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (participant «rav-adda-bar-ahava-unspecified» = true) ∧
    ((inPassage «rav-mordekhai» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 39).take 6 = ["התם", "כתיבי", "מיעוטי", "הכא", "לא", "כתיבי"]) ∧
    (returnsTo 1 true = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BreastAndThighOnAccountOfHerSon
