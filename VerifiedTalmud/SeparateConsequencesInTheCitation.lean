import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 69a:16. In the Mishnah cited by Rabbi Yirmeya of Difti, separate teruma eligibility from impurity status and assume no other grounds for entitlement. The historical text assigns liability to the adult offender and exempts the child. This comparison covers only the parties to that clause. -/
namespace Talmud.SeparateConsequencesInTheCitation
open Catalog

def words : List String := ["ומטמא", "את", "בועלה", "לטמא", "משכב", "התחתון", "כעליון", "נישאת", "לכהן", "אוכלת", "בתרומה", "בא", "עליה", "אחד", "מן", "הפסולין", "פסלה", "מן", "הכהונה", "ואם", "בא", "עליה", "אחד", "מכל", "העריות", "האמורות", "בתורה", "מומתין", "עליה", "והיא", "פטורה"]

def context69ap15 : List String := ["אמר", "רבי", "ירמיה", "מדפתי", "אף", "אנן", "נמי", "תנינא", "בת", "שלש", "שנים", "ויום", "אחד", "מתקדשת", "בביאה", "ואם", "בא", "עליה", "יבם", "קנאה", "וחייבין", "עליה", "משום", "אשת", "איש"]
def terumaByMarriage (marriedPriest disqualified : Bool) :=
  marriedPriest && !disqualified
def liableInCase (adultOffender : Bool) := adultOffender
def inPassage (p : Person) : Bool :=
  if p = «rav-yirmeyah-of-difti» then decide ((context69ap15.drop 0).take 4 = ["אמר", "רבי", "ירמיה", "מדפתי"]) else
  false

theorem textualCase (m d : Bool) :
    (inPassage «rav-yirmeyah-of-difti» = true ∧
     (words.drop 7).take 4 = ["נישאת", "לכהן", "אוכלת", "בתרומה"] ∧
     (words.drop 16).take 3 = ["פסלה", "מן", "הכהונה"]) ∧
    (terumaByMarriage m d = true ↔ m = true ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases d <;> decide

theorem consequence  :
    (inPassage «rav-yirmeyah-of-difti» = true ∧
     (words.drop 27).take 4 = ["מומתין", "עליה", "והיא", "פטורה"]) ∧
    (liableInCase true = true ∧ liableInCase false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SeparateConsequencesInTheCitation
