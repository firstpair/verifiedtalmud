import VerifiedTalmud.Catalog
/-! 75b:15. The complaint assumes intake must be followed by elimination. The alleged behavior of manna conflicts with that premise. This models the speakers’ expectation without asserting a physiological conclusion. -/
namespace Talmud.ThePremiseOfTheMannaComplaint
open Catalog

def words : List String := ["(במדבר", "יא,", "ו)", "ועתה", "נפשנו", "יבשה", "אין", "כל", "אמרו", "עתיד", "מן", "זה", "שתיפח", "במעיהם", "כלום", "יש", "ילוד", "אשה", "שמכניס", "ואינו", "מוציא"]

abbrev premise493 (intake output : Bool) := intake = true → output = true

theorem textualCase  :
    ((words.drop 8).take 6 = ["אמרו", "עתיד", "מן", "זה", "שתיפח", "במעיהם"] ∧
     (words.drop 14).take 7 = ["כלום", "יש", "ילוד", "אשה", "שמכניס", "ואינו", "מוציא"]) ∧
    (¬ premise493 true false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (o : Bool) :
    ((words.drop 14).take 7 = ["כלום", "יש", "ילוד", "אשה", "שמכניס", "ואינו", "מוציא"]) ∧
    (premise493 true o ↔ o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.ThePremiseOfTheMannaComplaint
