import VerifiedTalmud.Catalog
/-! 71a:23. On Rabbi Yoḥanan HaSandlar’s food prohibition the question turns on its legal source. Rav Aḥa and Ravina give the two views without assigning them here. Fix the other penalty conditions and test fitness at Torah level. The continuation restricts it to the other cases, slaughter for idolatry and the condemned ox. Group those two together and compare them with the Sabbath case. -/
namespace Talmud.TheSabbathClauseInThePenalty
open Catalog

def words : List String := ["בשלמא", "למ\"ד", "דאוריית'", "אמטו"]
def context71ap21 : List String := ["פליגי", "בה", "רב", "אחא", "ורבינא", "חד", "אמר", "מעשה", "שבת", "דאורייתא", "וחד", "אמר", "מעשה", "שבת", "דרבנן"]
def context71ap17 : List String := ["רבי", "יוחנן", "הסנדלר", "אומר", "בשוגג", "יאכל", "למוצאי", "שבת", "לאחרים", "ולא", "לו", "במזיד", "לא", "יאכל", "עולמית", "לא", "לו", "ולא", "לאחרים"]
def context71bp1 : List String := ["להכי", "פטרי", "רבנן", "אלא", "למ\"ד", "דרבנן", "אמאי", "פטרי", "רבנן"]
def context71bp2 : List String := ["אשארא", "אע\"ז", "ושור", "הנסקל"]
def context71ap15 : List String := ["אמרי", "סבר", "לה", "כרבי", "יוחנן", "הסנדלר"]


def excluded (sabbath biblical : Bool) := !sabbath || biblical

def inPassage (p : Person) : Bool :=
  if p = «rav-aha» then decide ((context71ap21.drop 2).take 2 = ["רב", "אחא"]) else
  if p = «ravina-(i)» then decide ((context71ap21.drop 4).take 1 = ["ורבינא"]) else
  if p = «rabbi-yohanan-hasandlar» then decide ((context71ap17.drop 0).take 3 = ["רבי", "יוחנן", "הסנדלר"]) else
  false

theorem intentional (biblical : Bool) :
    (inPassage «rabbi-yohanan-hasandlar» = true ∧
     inPassage «rav-aha» = true ∧
     inPassage «ravina-(i)» = true ∧
     (context71ap15.drop 1).take 5 = ["סבר", "לה", "כרבי", "יוחנן", "הסנדלר"] ∧
     (words.drop 0).take 4 = ["בשלמא", "למ\"ד", "דאוריית'", "אמטו"]) ∧
    ((excluded true biblical = true ↔ biblical = true) ∧ excluded true true ≠ excluded true false) := by
  refine ⟨by decide, ?_⟩
  cases biblical <;> decide

theorem scope (sabbath : Bool) :
    (inPassage «rav-aha» = true ∧
     inPassage «ravina-(i)» = true ∧
     (context71bp1.drop 0).take 9 = ["להכי", "פטרי", "רבנן", "אלא", "למ\"ד", "דרבנן", "אמאי", "פטרי", "רבנן"] ∧
     (context71bp2.drop 0).take 4 = ["אשארא", "אע\"ז", "ושור", "הנסקל"] ∧
     (words.drop 1).take 3 = ["למ\"ד", "דאוריית'", "אמטו"]) ∧
    ((excluded sabbath true ≠ excluded sabbath false ↔ sabbath = true) ∧ excluded false false = true) := by
  refine ⟨by decide, ?_⟩
  cases sabbath <;> decide

end Talmud.TheSabbathClauseInThePenalty
