import VerifiedTalmud.Catalog
/-! 22b:5–6. The first flag marks that their unexplained rulings proved wise, the second that a ruling is explained. If the unexplained ones are so wise, all the more the explained ones. He is the Tanna Rabbi Yehoshua ben Ḥananya. He humbled himself before Beit Shammai and fasted for having opposed them, until his teeth blackened; the definition counts his fast days only if he humbled himself. -/
namespace Talmud.BonesOfBeitShammai
open Catalog

def paragraph5 : List String := ["וזהו", "טעמן", "של", "ב\"ש"]
def paragraph6 : List String := ["מיד", "הלך", "ר'", "יהושע", "ונשתטח", "על", "קברי", "ב\"ש", "אמר", "נעניתי", "לכם", "עצמות", "ב\"ש", "ומה", "סתומות", "שלכם", "כך", "מפורשות", "על", "אחת", "כמה", "וכמה", "אמרו", "כל", "ימיו", "הושחרו", "שיניו", "מפני", "תעניותיו"]

def words : List String := paragraph5 ++ paragraph6
abbrev fortiori (sealedReasonWise explained : Bool) : Bool := sealedReasonWise || explained
abbrev fastDays (humbled : Bool) (days : Nat) : Nat := if humbled then days else 0

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 6).take 2 = ["ר'", "יהושע"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 17).take 9 = ["ומה", "סתומות", "שלכם", "כך", "מפורשות", "על", "אחת", "כמה", "וכמה"]) ∧
    (fortiori true e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (n : Nat) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 29).take 4 = ["הושחרו", "שיניו", "מפני", "תעניותיו"]) ∧
    (fastDays true n = n ∧ fastDays false n = 0) := by
  refine ⟨by decide, ?_⟩
  simp [fastDays]

end Talmud.BonesOfBeitShammai
