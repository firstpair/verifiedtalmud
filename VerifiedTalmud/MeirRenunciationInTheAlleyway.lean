import VerifiedTalmud.Catalog
/-! 73b:8–9. The first flag marks a resident who forgot to join, the second that he renounced his rights. The baraita shows that for Rabbi Meir renunciation in an alleyway is effective. The latter clause must speak of one who did not renounce; then carrying depends on whether anyone forgot. -/
namespace Talmud.MeirRenunciationInTheAlleyway
open Catalog

def paragraph8 : List String := ["וכי", "תימא", "קסבר", "רבי", "מאיר", "אין", "ביטול", "רשות", "במבוי", "והא", "תניא", "שהרי", "ביטל", "לכם", "רשותו", "דברי", "רבי", "מאיר"]
def paragraph9 : List String := ["אלא", "פשיטא", "דלא", "בטיל", "ומדסיפא", "דלא", "בטיל", "רישא", "נמי", "דלא", "בטיל", "רישא", "וסיפא", "רבי", "מאיר", "מציעתא", "רבנן"]

def words : List String := paragraph8 ++ paragraph9
abbrev carryInAlley (forgot renounced : Bool) := !forgot || renounced

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 2).take 4 = ["קסבר", "רבי", "מאיר", "אין"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 11).take 7 = ["שהרי", "ביטל", "לכם", "רשותו", "דברי", "רבי", "מאיר"]) ∧
    (carryInAlley true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 18).take 4 = ["אלא", "פשיטא", "דלא", "בטיל"]) ∧
    (carryInAlley f false = !f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.MeirRenunciationInTheAlleyway
