import VerifiedTalmud.Catalog
/-! 21a:8–10. The first flag marks an act that suits the owner, like moisture in the olive vat, the second an act actually carried out. For Rabbi Elazar the first suffices. The flags are as before. As an eiruv carried by a monkey is valid, a mission actually carried out counts even through one unfit for agency. -/
namespace Talmud.AgencyOfTheDeafMuteLikeOlivesAndMonkeys
open Catalog

def paragraph8 : List String := ["א\"ר", "אלעזר", "עשאום", "כמעטן", "של", "זיתים"]
def paragraph9 : List String := ["דתנן", "הזיתים", "מאימתי", "מקבלין", "טומאה", "משיזיעו", "זיעת", "המעטן", "ולא", "זיעת", "הקופה"]
def paragraph10 : List String := ["רבי", "יוחנן", "אמר", "כאותה", "ששנינו", "נתנו", "ע\"ג", "הקוף", "והוליכו", "או", "ע\"ג", "הפיל", "והוליכו", "(ואמר", "לאחר", "לקבלו", "ממנו)", "הרי", "זה", "עירוב", "אלמא", "קא", "עבדא", "שליחותיה", "ה\"נ", "איתעביד", "שליחותיה"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev counts (suitsOwner actDone : Bool) : Bool := suitsOwner || actDone

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 1).take 1 = ["אלעזר"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 17).take 2 = ["רבי", "יוחנן"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 2).take 4 = ["עשאום", "כמעטן", "של", "זיתים"]) ∧
    (counts true d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 34).take 7 = ["הרי", "זה", "עירוב", "אלמא", "קא", "עבדא", "שליחותיה"]) ∧
    (counts s true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.AgencyOfTheDeafMuteLikeOlivesAndMonkeys
