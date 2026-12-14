import VerifiedTalmud.Catalog
/-! 17a:17–20. The first flag says the gatherer belongs to a camp going out to war, the second that the wood is dry. On the last answer, Joshua’s stipulation covers moist thorns for everyone, so moist wood is permitted whether or not one is in a camp. The camp’s permission reaches dry wood, which Joshua’s stipulation does not cover; outside a camp dry wood remains forbidden. -/
namespace Talmud.JoshuasThornsAndTheCampsDryWood
open Catalog

def paragraph17 : List String := ["מותרין", "בגזל", "עצים", "יבשים:", "האי", "תקנתא", "דיהושע", "הוה", "דאמר", "מר", "עשרה", "תנאים", "התנה", "יהושע", "שיהו", "מרעין", "בחורשין", "ומלקטין", "עצים", "משדותיהן"]
def paragraph18 : List String := ["התם", "בהיזמי", "והיגי", "הכא", "בשאר", "עצים"]
def paragraph19 : List String := ["אי", "נמי", "התם", "במחוברין", "הכא", "בתלושין"]
def paragraph20 : List String := ["אי", "נמי", "התם", "בלחין", "הכא", "ביבשים:"]

def words : List String := paragraph17 ++ paragraph18 ++ paragraph19 ++ paragraph20
abbrev woodPermitted (inCamp dry : Bool) : Bool := inCamp || !dry

def inPassage (p : Person) : Bool :=
  if p = «joshua» then decide ((words.drop 12).take 2 = ["התנה", "יהושע"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «joshua» = true ∧
     (words.drop 10).take 4 = ["עשרה", "תנאים", "התנה", "יהושע"]) ∧
    (woodPermitted c false = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    (inPassage «joshua» = true ∧
     (words.drop 32).take 6 = ["אי", "נמי", "התם", "בלחין", "הכא", "ביבשים:"]) ∧
    (woodPermitted false true = false ∧ woodPermitted true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.JoshuasThornsAndTheCampsDryWood
