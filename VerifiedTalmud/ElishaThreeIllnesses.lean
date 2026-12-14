import VerifiedTalmud.Catalog
/-! 47a:5–6. The flags mark the illness for the bears sent against the children, the one for pushing Gehazi away with both hands, and the illness of which he died. The first flag marks the left hand pushing away, the second the right hand drawing near. Elisha with Gehazi, and Yehoshua ben Peraḥya with his student, pushed with both hands, so nothing drew them near. -/
namespace Talmud.ElishaThreeIllnesses
open Catalog

def paragraph5 : List String := ["תנו", "רבנן", "שלשה", "חלאין", "חלה", "אלישע", "אחד", "שגירה", "דובים", "בתינוקות", "ואחד", "שדחפו", "לגחזי", "בשתי", "ידים", "ואחד", "שמת", "בו", "שנאמר", "(מלכים", "ב", "יג,", "יד)", "ואלישע", "חלה", "את", "חליו", "אשר", "ימות", "בו"]
def paragraph6 : List String := ["תנו", "רבנן", "לעולם", "תהא", "שמאל", "דוחה", "וימין", "מקרבת", "לא", "כאלישע", "שדחפו", "לגחזי", "בשתי", "ידיו", "ולא", "כיהושע", "בן", "פרחיה", "שדחפו", "[להנוצרי]", "(לאחד", "מתלמידיו)", "בשתי", "ידיו"]

def words : List String := paragraph5 ++ paragraph6
abbrev illnesses (bears pushedGehazi final : Bool) : Nat := (if bears then 1 else 0) + (if pushedGehazi then 1 else 0) + (if final then 1 else 0)
abbrev properRebuke (leftPushes rightDraws : Bool) : Bool := leftPushes && rightDraws

def inPassage (p : Person) : Bool :=
  if p = «elisha» then decide ((words.drop 5).take 1 = ["אלישע"]) else
  if p = «gechazi» then decide ((words.drop 12).take 1 = ["לגחזי"]) else
  if p = «yehoshua-b-perachya» then decide ((words.drop 45).take 3 = ["כיהושע", "בן", "פרחיה"]) else
  false

theorem textualCase  :
    (inPassage «elisha» = true ∧
     inPassage «gechazi» = true ∧
     inPassage «yehoshua-b-perachya» = true ∧
     (words.drop 2).take 4 = ["שלשה", "חלאין", "חלה", "אלישע"]) ∧
    (illnesses true true true = 3 ∧ illnesses true false true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (l : Bool) :
    (inPassage «elisha» = true ∧
     inPassage «gechazi» = true ∧
     inPassage «yehoshua-b-perachya» = true ∧
     (words.drop 32).take 6 = ["לעולם", "תהא", "שמאל", "דוחה", "וימין", "מקרבת"]) ∧
    (properRebuke true true = true ∧ properRebuke l false = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.ElishaThreeIllnesses
