import VerifiedTalmud.Catalog
/-! 4a:12–16. Rabba says one phrase comes and teaches about the other, as with the tenant and the hired worker of a priest: neither the one acquired permanently nor the one acquired for six years eats teruma. The flags mark a permanent and a six-year acquisition. The tenant and the hired worker are two people, so the Torah writes even what could be derived a fortiori; the maidservant is one person, and once she leaves in her youth nothing need be written about her adulthood. The first flag marks two separate people, the second a ruling derivable by inference. -/
namespace Talmud.TenantAndHiredWorkerTwoBodies
open Catalog

def paragraph12 : List String := ["אמר", "רבה", "בא", "זה", "ולמד", "על", "זה"]
def paragraph13 : List String := ["מידי", "דהוה", "אתושב", "ושכיר", "דתניא", "תושב", "זה", "קנוי", "קנין", "עולם", "שכיר", "זה", "קנוי", "קנין", "שנים"]
def paragraph14 : List String := ["יאמר", "תושב", "ולא", "יאמר", "שכיר", "ואני", "אומר", "קנוי", "קנין", "עולם", "אינו", "אוכל", "קנוי", "קנין", "שנים", "לא", "כ\"ש"]
def paragraph15 : List String := ["אילו", "כן", "הייתי", "אומר", "תושב", "זה", "קנוי", "קנין", "שנים", "אבל", "קנוי", "קנין", "עולם", "אוכל", "בא", "שכיר", "ולימד", "על", "תושב", "שאע\"פ", "שקנוי", "קנין", "עולם", "אינו", "אוכל"]
def paragraph16 : List String := ["א\"ל", "אביי", "מי", "דמי", "התם", "תרי", "גופי", "נינהו", "דכי", "נמי", "כתב", "רחמנא", "תושב", "נרצע", "לא", "יאכל", "והדר", "כתב", "אידך", "הוה", "שכיר", "מילתא", "דאתיא", "בק\"ו", "ומילתא", "דאתיא", "בק\"ו", "טרח", "וכתב", "לה", "קרא"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16
abbrev eatsTeruma (permanent sixYears : Bool) : Bool := !(permanent || sixYears)
abbrev verseWritten (twoBodies derivable : Bool) : Bool := twoBodies || !derivable

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 0).take 2 = ["אמר", "רבה"]) else
  if p = «abaye» then decide ((words.drop 65).take 1 = ["אביי"]) else
  false

theorem textualCase  :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 0).take 7 = ["אמר", "רבה", "בא", "זה", "ולמד", "על", "זה"]) ∧
    (eatsTeruma true false = false ∧ eatsTeruma false true = false ∧ eatsTeruma false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 65).take 7 = ["אביי", "מי", "דמי", "התם", "תרי", "גופי", "נינהו"]) ∧
    (verseWritten true d = true ∧ verseWritten false true = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.TenantAndHiredWorkerTwoBodies
