import VerifiedTalmud.Catalog
/-! 57a:24. The flags record that disabling a limb would have sufficed and that the pursuer was killed instead. The teaching is that of Rabbi Yonatan ben Shaul, who has no catalog entry. Abaye proposes this tanna as the possible source of an untaught clause. The model covers only the stated case. -/
namespace Talmud.PursuerSavedByLimb
open Catalog

def words : List String := ["כיוצא", "בו", "דשפיכות", "דמים", "לא", "תניא", "אמר", "אביי", "אי", "משכחת", "דתניא", "רבי", "יונתן", "בן", "שאול", "היא", "דתניא", "רבי", "יונתן", "בן", "שאול", "אומר", "רודף", "אחר", "חבירו", "להורגו", "ויכול", "להצילו", "באחד", "מאבריו", "ולא", "הציל"]

abbrev liable (couldDisable killed : Bool) := couldDisable && killed

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 7).take 1 = ["אביי"]) else
  false

theorem textualCase (c k : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 22).take 10 = ["רודף", "אחר", "חבירו", "להורגו", "ויכול", "להצילו", "באחד", "מאבריו", "ולא", "הציל"]) ∧
    (liable c k = true ↔ c = true ∧ k = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases k <;> decide

theorem consequence (k : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 6).take 5 = ["אמר", "אביי", "אי", "משכחת", "דתניא"]) ∧
    (liable false k = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.PursuerSavedByLimb
