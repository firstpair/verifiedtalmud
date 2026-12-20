import VerifiedTalmud.Catalog
/-! 13a:6, 13a:7. The case of a partly free person lacks one alternative. It cannot alone decide the disagreement between Rav Yehuda and Rav Naḥman about a two-sided proposal. The bathhouse or press yields equal rental shares. Count in units giving an even total. For personal use the next side reverses which side of the offer is unavailable. -/
namespace Talmud.TheMissingSideOfTheOffer
open Catalog

def paragraph6 : List String := ["שאני", "הכא", "דאגוד", "איכא", "גוד", "ליכא"]
def paragraph7 : List String := ["תא", "שמע", "שני", "אחין", "אחד", "עני", "ואחד", "עשיר", "והניח", "להן", "אביהן", "מרחץ", "ובית", "הבד", "עשאן", "לשכר", "השכר", "לאמצע", "עשאן", "לעצמו", "הרי", "עשיר", "אומר", "לעני"]
def context13ap2 : List String := ["ולא", "את", "הטרקלין", "כו':", "אין", "בהן", "כדי", "לזה", "וכדי", "לזה", "מהו", "רב", "יהודה", "אמר", "אית", "דינא", "דגוד", "או", "אגוד", "רב", "נחמן", "אמר", "לית", "דינא", "דגוד", "או", "אגוד"]
def context13bp1 : List String := ["קח", "לך", "עבדים", "וירחצו", "במרחץ", "קח", "לך", "זיתים", "ובא", "ועשה", "בבית", "הבד", "התם", "נמי", "גוד", "איכא", "אגוד", "ליכא"]
def words : List String := paragraph6 ++ paragraph7

def reciprocal (buy sell : Bool) := buy && sell
def rentShare (total : Nat) := total / 2

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((context13ap2.drop 11).take 2 = ["רב", "יהודה"]) else
  if p = «rav-nachman-b-yaakov» then decide ((context13ap2.drop 19).take 2 = ["רב", "נחמן"]) else
  false

theorem oneDirection (b : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 2).take 4 = ["דאגוד", "איכא", "גוד", "ליכא"]) ∧
    (reciprocal true false = false ∧ reciprocal b true = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem brothers (n : Nat) :
    ((context13bp1.drop 12).take 6 = ["התם", "נמי", "גוד", "איכא", "אגוד", "ליכא"] ∧
     (words.drop 8).take 6 = ["שני", "אחין", "אחד", "עני", "ואחד", "עשיר"] ∧
     (words.drop 20).take 4 = ["עשאן", "לשכר", "השכר", "לאמצע"] ∧
     (words.drop 24).take 2 = ["עשאן", "לעצמו"]) ∧
    (rentShare (n+n) = n ∧ reciprocal false true = false) := by
  refine ⟨by decide, ?_⟩
  simp [rentShare,reciprocal] <;> omega

end Talmud.TheMissingSideOfTheOffer
