import VerifiedTalmud.Catalog
/-! 3a:11–13. The flag marks an intent of the same type, another offering, as against non-sacred meat. Intent for a burnt offering disqualifies; intent for non-sacred meat does not. A partition of boards in an oven is not a vessel and has no effect, just as non-sacred intent has no effect on an offering. -/
namespace Talmud.NonSacredIntentLikeOvenPartition
open Catalog

def paragraph11 : List String := ["ורמא", "מילתא", "אחריתי", "מי", "אמר", "רב", "יהודה", "אמר", "רב", "חטאת", "ששחטה", "לשם", "עולה", "פסולה", "שחטה", "לשם", "חולין", "כשירה", "אלמא", "דמינה", "מחריב", "בה", "דלא", "מינה", "לא", "מחריב", "בה"]
def paragraph12 : List String := ["והתניא", "(ויקרא", "יא,", "לג)", "תוכו", "ולא", "תוך", "תוכו", "ואפי'", "כלי", "שטף", "מציל"]
def paragraph13 : List String := ["ושני", "עשו", "חולין", "אצל", "קדשים", "כמחיצה", "אצל", "תנור", "מה", "מחיצה", "אצל", "תנור", "לא", "מהניא", "לה", "כלל", "אף", "חולין", "אצל", "קדשים", "לא", "מהניא", "ליה", "כלל"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev disqualifies (sameType : Bool) : Bool := sameType

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 6).take 1 = ["יהודה"]) else
  if p = «rav» then decide ((words.drop 5).take 1 = ["רב"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 9).take 9 = ["חטאת", "ששחטה", "לשם", "עולה", "פסולה", "שחטה", "לשם", "חולין", "כשירה"]) ∧
    (disqualifies true = true ∧ disqualifies false = false ∧ disqualifies t = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 44).take 3 = ["כמחיצה", "אצל", "תנור"]) ∧
    (disqualifies false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NonSacredIntentLikeOvenPartition
