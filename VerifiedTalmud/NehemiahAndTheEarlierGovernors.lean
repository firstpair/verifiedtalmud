import VerifiedTalmud.Catalog
/-! 93b:17. Rav Yosef’s reading requires that Daniel fall within the predecessors covered by the general criticism. Given that inclusion, the consequence follows for Daniel. A general claim about a nonempty group leaves room for a person outside it to be free of the criticism. Application to Daniel depends on the further identification. -/
namespace Talmud.NehemiahAndTheEarlierGovernors
open Catalog

def words : List String := ["רב", "יוסף", "אמר", "מפני", "שסיפר", "בגנותן", "של", "ראשונים", "שנאמר", "(נחמיה", "ה,", "טו)", "והפחות", "הראשונים", "אשר", "לפני", "הכבידו", "על", "העם", "ויקחו", "מהם", "בלחם", "ויין", "אחד", "כסף", "שקלים", "ארבעים", "וגו'", "ואף", "על", "דניאל", "שגדול", "ממנו", "סיפר"]

def speaksOf (earlier : Nat → Prop) (criticism : Nat → Prop) := ∀ p, earlier p → criticism p

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 0).take 2 = ["רב", "יוסף"]) else
  if p = «daniel» then decide ((words.drop 30).take 1 = ["דניאל"]) else
  false

theorem textualCase (e c : Nat → Prop) (d : Nat) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «daniel» = true ∧
     (words.drop 3).take 5 = ["מפני", "שסיפר", "בגנותן", "של", "ראשונים"] ∧
     (words.drop 28).take 6 = ["ואף", "על", "דניאל", "שגדול", "ממנו", "סיפר"]) ∧
    (speaksOf e c → e d → c d) := by
  refine ⟨by decide, ?_⟩
  exact fun h => h d

theorem consequence  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «daniel» = true ∧
     (words.drop 12).take 7 = ["והפחות", "הראשונים", "אשר", "לפני", "הכבידו", "על", "העם"] ∧
     (words.drop 28).take 3 = ["ואף", "על", "דניאל"]) ∧
    (∃ e c : Nat → Prop, speaksOf e c ∧ e 1 ∧ ¬c 0) := by
  refine ⟨by decide, ?_⟩
  exact ⟨fun x => x = 1, fun x => x = 1, fun _ h => h, rfl, by decide⟩

end Talmud.NehemiahAndTheEarlierGovernors
