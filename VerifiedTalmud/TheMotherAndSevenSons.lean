import VerifiedTalmud.Catalog
/-! 57b:14. Rav Yehuda identifies a mother and seven sons. Bringing the first son before the emperor leaves six sons still to appear. The mother is distinct from this count. If the sons appear one at a time without repetition, at no stage can the number who have appeared equal the number still to appear. -/
namespace Talmud.TheMotherAndSevenSons
open Catalog

def words : List String := ["ורב", "יהודה", "אמר", "זו", "אשה", "ושבעה", "בניה", "אתיוהו", "קמא", "לקמיה", "דקיסר", "אמרו", "ליה", "פלח", "לעבודת", "כוכבים", "אמר", "להו", "כתוב", "בתורה", "(שמות", "כ,", "ב)", "אנכי", "ה'", "אלהיך", "אפקוהו", "וקטלוהו"]

def childrenLeft (heard : Nat) := 7 - heard

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 0).take 2 = ["ורב", "יהודה"]) else
  false

theorem textualCase (heard : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 0).take 7 = ["ורב", "יהודה", "אמר", "זו", "אשה", "ושבעה", "בניה"] ∧
     (words.drop 7).take 4 = ["אתיוהו", "קמא", "לקמיה", "דקיסר"]) ∧
    (heard = 1 → childrenLeft heard = 6 ∧ heard + childrenLeft heard + 1 = 8) := by
  refine ⟨by decide, ?_⟩
  unfold childrenLeft
  omega

theorem consequence (n : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 3).take 4 = ["זו", "אשה", "ושבעה", "בניה"]) ∧
    (n ≤ 7 → n ≠ childrenLeft n) := by
  refine ⟨by decide, ?_⟩
  unfold childrenLeft
  omega

end Talmud.TheMotherAndSevenSons
