import VerifiedTalmud.Catalog
/-! 104b:17–18. The first flag marks slaughter for the offering’s sake, the second sprinkling for its sake. Both are needed. Rabbi Elazar son of Rabbi Shimon, written with an abbreviation, is not named. The first flag marks that the yevama spat, the second Rabbi Akiva’s view as assumed. On that assumption spitting alone does not disqualify her. -/
namespace Talmud.LoavesConsecratedBySlaughterAndSprinkling
open Catalog

def paragraph17 : List String := ["ר'", "אלעזר", "בר\"ש", "אומר", "לעולם", "אינו", "קדוש", "עד", "שישחוט", "לשמן", "ויזרוק", "דמן", "לשמן"]
def paragraph18 : List String := ["ומי", "אמר", "ר'", "עקיבא", "רקיקה", "לא", "פסלה", "והתניא", "חלצה", "ולא"]

def words : List String := paragraph17 ++ paragraph18
abbrev consecrated (slaughterForSake sprinkleForSake : Bool) : Bool := slaughterForSake && sprinkleForSake
abbrev disqualifies (spat akivaView : Bool) : Bool := spat && !akivaView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 16).take 2 = ["עקיבא", "רקיקה"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 5).take 8 = ["אינו", "קדוש", "עד", "שישחוט", "לשמן", "ויזרוק", "דמן", "לשמן"]) ∧
    (consecrated true s = s ∧ consecrated false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 17).take 3 = ["רקיקה", "לא", "פסלה"]) ∧
    (disqualifies s true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.LoavesConsecratedBySlaughterAndSprinkling
