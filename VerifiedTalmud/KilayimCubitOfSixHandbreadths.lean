import VerifiedTalmud.Catalog
/-! 4a:3–4. Six handbreadths, provided they are not exact. Rabban Shimon ben Gamliel of the baraita is taken to be Rabban Shimon ben Gamliel II. The model gives five handbreadths to other cubits, as Abaye held earlier on 3b. Abaye says he holds as Rabban Shimon ben Gamliel, who limits the six-handbreadth cubit to diverse kinds; the others are one handbreadth shorter. -/
namespace Talmud.KilayimCubitOfSixHandbreadths
open Catalog

def paragraph3 : List String := ["והא", "מדקתני", "סיפא", "רשב\"ג", "אומר", "כל", "אמות", "שאמרו", "חכמים", "בכלאים", "באמה", "בת", "ששה", "ובלבד", "שלא", "יהו", "מצומצמות", "מכלל", "דתנא", "קמא", "כל", "אמות", "קאמר"]
def paragraph4 : List String := ["אמר", "לך", "אביי", "ולאו", "מי", "איכא", "רשב\"ג", "דקאי", "כוותי", "אנא", "דאמרי", "כרשב\"ג"]

def words : List String := paragraph3 ++ paragraph4
abbrev handbreadths (kilayim : Bool) : Nat := if kilayim then 6 else 5

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 3).take 2 = ["רשב\"ג", "אומר"]) else
  if p = «abaye» then decide ((words.drop 23).take 3 = ["אמר", "לך", "אביי"]) else
  false

theorem textualCase  :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 3).take 14 = ["רשב\"ג", "אומר", "כל", "אמות", "שאמרו", "חכמים", "בכלאים", "באמה", "בת", "ששה", "ובלבד", "שלא", "יהו", "מצומצמות"]) ∧
    (handbreadths true = 6) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 23).take 9 = ["אמר", "לך", "אביי", "ולאו", "מי", "איכא", "רשב\"ג", "דקאי", "כוותי"]) ∧
    (handbreadths true - handbreadths false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.KilayimCubitOfSixHandbreadths
