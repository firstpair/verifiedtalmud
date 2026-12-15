import VerifiedTalmud.Catalog
/-! 101a:2–3. Restrict the choices to the two proposed readings and assume the verses perform distinct work. The later verse supplies the fixed species reading. Compare the two possible assignments of the earlier one. -/
namespace Talmud.TwoUsesOfImpureInTheRedemptionVerses
open Catalog

def paragraph2 : List String := ["ובעל", "מום", "היכא", "איקרי", "טמא", "דתניא", "(ויקרא", "כז,", "יא)", "ואם", "כל", "בהמה", "טמאה", "אשר", "לא", "יקריבו", "ממנה", "קרבן", "לה'", "בבעלי", "מומין", "שנפדין", "הכתוב", "מדבר"]
def paragraph3 : List String := ["אתה", "אומר", "בבעלי", "מומין", "שנפדו", "או", "אינו", "אלא", "בבהמה", "טמאה", "ממש", "כשהוא", "אומר", "(ויקרא", "כז,", "כז)", "ואם", "בבהמה", "הטמאה", "ופדה", "בערכך", "הרי", "בהמה", "טמאה", "אמורה", "הא", "מה", "אני", "מקיים", "ואם", "כל", "בהמה", "טמאה", "בבעלי", "מומין", "שנפדו", "הכתוב", "מדבר"]

def words : List String := paragraph2 ++ paragraph3
inductive Reading where | blemish | species deriving DecidableEq
abbrev distinctUses (earlier : Reading) := earlier ≠ Reading.species

theorem textualCase (r : Reading) :
    ((words.drop 24).take 11 = ["אתה", "אומר", "בבעלי", "מומין", "שנפדו", "או", "אינו", "אלא", "בבהמה", "טמאה", "ממש"] ∧
     (words.drop 40).take 5 = ["ואם", "בבהמה", "הטמאה", "ופדה", "בערכך"]) ∧
    (distinctUses r ↔ r = .blemish) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    ((words.drop 45).take 4 = ["הרי", "בהמה", "טמאה", "אמורה"] ∧
     (words.drop 57).take 5 = ["בבעלי", "מומין", "שנפדו", "הכתוב", "מדבר"]) ∧
    (¬ distinctUses .species ∧ distinctUses .blemish) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoUsesOfImpureInTheRedemptionVerses
