import VerifiedTalmud.Catalog
/-! 97a:15. The number is the height in handbreadths at which the object passes through the public domain. Below three everyone holds one liable. Between three and ten handbreadths Rabbi Akiva holds one liable and the Sages exempt; above ten it is only a rabbinic prohibition. Rabbi Akiva appears only in an abbreviation and is not modeled. -/
namespace Talmud.BetweenThreeAndTenHandbreadths
open Catalog

def words : List String := ["תניא", "נמי", "הכי", "בתוך", "ג'", "דברי", "הכל", "חייב", "למעלה", "מי'", "אינו", "אלא", "משום", "שבות", "ואם", "היו", "רשויות", "שלו", "מותר", "מג'", "ועד", "עשרה", "ר\"ע", "מחייב", "וחכמים", "פוטרין"]

abbrev sagesLiable (h : Nat) : Prop := h < 3
abbrev akivaLiable (h : Nat) : Prop := h < 10

theorem textualCase (h : Nat) :
    ((words.drop 3).take 5 = ["בתוך", "ג'", "דברי", "הכל", "חייב"]) ∧
    (sagesLiable h → akivaLiable h) := by
  refine ⟨by decide, ?_⟩
  unfold sagesLiable akivaLiable
  omega

theorem consequence (h : Nat) :
    ((words.drop 19).take 7 = ["מג'", "ועד", "עשרה", "ר\"ע", "מחייב", "וחכמים", "פוטרין"]) ∧
    (h = 5 → akivaLiable h ∧ ¬ sagesLiable h) := by
  refine ⟨by decide, ?_⟩
  unfold sagesLiable akivaLiable
  omega

end Talmud.BetweenThreeAndTenHandbreadths
