import VerifiedTalmud.Catalog
/-! 93b:4–7. Values are in illustrative units: seeds worth 10 and expenses of 4. The first tanna repays the seeds only; those cited as some say, whom Rav Ḥisda identifies as Rabban Shimon ben Gamliel, add the expenses. Rabban Shimon ben Gamliel of the mishna is taken as rabban-shimon-b-gamliel-(ii). First flag: garden seeds, which are not eaten; second: flax seed, which may be bought for eating. The seller is responsible for garden seeds but not for flax seed. -/
namespace Talmud.SeedRefundAndTheBuyersExpenses
open Catalog

def paragraph4 : List String := ["ת\"ר", "מהו", "נותן", "לו", "דמי", "זרע", "ולא", "הוצאה", "ויש", "אומרים", "אף", "הוצאה"]
def paragraph5 : List String := ["מאן", "יש", "אומרים", "אמר", "רב", "חסדא", "רשב\"ג", "היא"]
def paragraph6 : List String := ["הי", "רבן", "שמעון", "בן", "גמליאל", "אילימא", "רשב\"ג", "דמתני'", "דתנן", "המוכר", "פירות", "לחבירו", "וזרען", "ולא", "צמחו", "ואפילו", "זרע", "פשתן", "אינו", "חייב", "באחריותן", "(הא", "זרעוני", "גינה", "שאינן", "נאכלין", "חייב", "באחריותן)"]
def paragraph7 : List String := ["אימא", "סיפא", "רשב\"ג", "אומר", "זרעוני", "גינה", "שאינן", "נאכלין", "חייב", "באחריותן", "ת\"ק", "נמי", "הכי", "קאמר", "זרע", "פשתן", "הוא", "דאינו", "חייב", "באחריותן", "הא", "זרעוני", "גינה", "שאינן", "נאכלין", "חייב", "באחריותן"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7
abbrev refund (seedValue expenses : Nat) (sbgView : Bool) : Nat := if sbgView then seedValue + expenses else seedValue
abbrev liableFor (gardenSeed flaxSeed : Bool) : Bool := gardenSeed && !flaxSeed

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 17).take 1 = ["חסדא"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 24).take 1 = ["גמליאל"]) else
  false

theorem textualCase  :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 2).take 6 = ["נותן", "לו", "דמי", "זרע", "ולא", "הוצאה"]) ∧
    (refund 10 4 false = 10 ∧ refund 10 4 true = 14) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 50).take 8 = ["רשב\"ג", "אומר", "זרעוני", "גינה", "שאינן", "נאכלין", "חייב", "באחריותן"]) ∧
    (liableFor true false = true ∧ liableFor false f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.SeedRefundAndTheBuyersExpenses
