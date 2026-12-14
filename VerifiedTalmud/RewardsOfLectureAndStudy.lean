import VerifiedTalmud.Catalog
/-! 6b:11–13. Number the three sayings in order: the lecture, the assembly, the legal tradition. Abaye speaks of the crowding at the assembly and Rava of the reasoning in a tradition. -/
namespace Talmud.RewardsOfLectureAndStudy
open Catalog

def paragraph11 : List String := ["אמר", "ר'", "זירא", "אגרא", "דפרקא", "רהטא"]
def paragraph12 : List String := ["אמר", "אביי", "אגרא", "דכלה", "דוחקא"]
def paragraph13 : List String := ["אמר", "רבא", "אגרא", "דשמעתא", "סברא"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev sayingOf (n : Nat) : Option Person := if n = 1 then some «rav-zera» else if n = 2 then some «abaye» else if n = 3 then some «rava» else none

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 2).take 1 = ["זירא"]) else
  if p = «abaye» then decide ((words.drop 7).take 1 = ["אביי"]) else
  if p = «rava» then decide ((words.drop 12).take 1 = ["רבא"]) else
  false

theorem textualCase  :
    (inPassage «rav-zera» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 3).take 3 = ["אגרא", "דפרקא", "רהטא"]) ∧
    (sayingOf 1 = some «rav-zera») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-zera» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 8).take 3 = ["אגרא", "דכלה", "דוחקא"] ∧
     (words.drop 13).take 3 = ["אגרא", "דשמעתא", "סברא"]) ∧
    (sayingOf 2 = some «abaye» ∧ sayingOf 3 = some «rava» ∧ sayingOf 4 = none) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RewardsOfLectureAndStudy
