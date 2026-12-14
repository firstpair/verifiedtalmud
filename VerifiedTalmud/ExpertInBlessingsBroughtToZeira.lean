import VerifiedTalmud.Catalog
/-! 38a:16. The flags mark that he is a great man and that he is expert in blessings. The praise has both parts. The son of Rav Zevid and his brother are not named in the catalog. The flags mark that the man is praised and that he comes to them. Rabbi Zeira asks that he be brought to him then. -/
namespace Talmud.ExpertInBlessingsBroughtToZeira
open Catalog

def words : List String := ["משתבחין", "ליה", "רבנן", "לרבי", "זירא", "[את]", "בר", "רב", "זביד", "אחוה", "דר\"ש", "בר", "רב", "זביד", "דאדם", "גדול", "הוא", "ובקי", "בברכות", "הוא", "אמר", "להם", "לכשיבא", "לידכם", "הביאוהו", "לידי", "זמנא", "חדא", "איקלע", "לגביה", "אפיקו", "ליה", "ריפתא", "פתח", "ואמר", "מוציא", "אמר", "זה", "הוא", "שאומרים", "עליו", "דאדם", "גדול", "הוא", "ובקי", "בברכות", "הוא", "בשלמא", "אי", "אמר", "המוציא"]

abbrev praised (great expertInBlessings : Bool) : Bool := great && expertInBlessings
abbrev bringHim (praised arrives : Bool) : Bool := praised && arrives

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 3).take 2 = ["לרבי", "זירא"]) else
  false

theorem textualCase (g e : Bool) :
    (inPassage «rav-zera» = true ∧
     (words.drop 14).take 5 = ["דאדם", "גדול", "הוא", "ובקי", "בברכות"]) ∧
    (praised g e = true ↔ g = true ∧ e = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases e <;> decide

theorem consequence (p a : Bool) :
    (inPassage «rav-zera» = true ∧
     (words.drop 22).take 4 = ["לכשיבא", "לידכם", "הביאוהו", "לידי"]) ∧
    (bringHim p a = true ↔ p = true ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases a <;> decide

end Talmud.ExpertInBlessingsBroughtToZeira
