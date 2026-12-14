import VerifiedTalmud.Catalog
/-! 11b:10–11. Any of three changes makes her impure: the bleeding stopped after relations, a night passed without relations, or the colour of the blood changed. Only for handling pure items. For her husband she is permitted without them. -/
namespace Talmud.BloodAfterASkippedNight
open Catalog

def paragraph10 : List String := ["אבל", "פסקה", "מחמת", "תשמיש", "וראתה", "טמאה", "עבר", "לילה", "אחת", "בלא", "תשמיש", "וראתה", "טמאה", "נשתנו", "מראה", "דמים", "שלה", "טמאה"]
def paragraph11 : List String := ["פעמים", "היא", "צריכה", "וכו'", "א\"ר", "יהודה", "אמר", "שמואל", "לא", "שנו", "אלא", "לטהרות", "אבל", "לבעלה", "מותרת", "פשיטא", "שחרית", "תנן"]

def words : List String := paragraph10 ++ paragraph11
abbrev attributedToWound (stoppedAfterRelations nightSkipped colourChanged : Bool) := !(stoppedAfterRelations || nightSkipped || colourChanged)
abbrev mustExamine (forPureItems forHusband : Bool) := forPureItems

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 23).take 5 = ["יהודה", "אמר", "שמואל", "לא", "שנו"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 24).take 4 = ["אמר", "שמואל", "לא", "שנו"]) else
  false

theorem textualCase (s n c : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 6).take 7 = ["עבר", "לילה", "אחת", "בלא", "תשמיש", "וראתה", "טמאה"]) ∧
    (attributedToWound s n c = true ↔ s = false ∧ n = false ∧ c = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases n <;> cases c <;> decide

theorem consequence (p h : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 26).take 7 = ["לא", "שנו", "אלא", "לטהרות", "אבל", "לבעלה", "מותרת"]) ∧
    (mustExamine p h = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases h <;> decide

end Talmud.BloodAfterASkippedNight
