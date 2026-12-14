import VerifiedTalmud.Catalog
/-! 7a:3. The first flag marks that he ruled it permitted, the second that he did it himself. The first version reports his ruling. The flags are as before. The second version reports his own practice; either way the act is permitted on Shabbat. -/
namespace Talmud.RavZevidOnTheFirstIntercourse
open Catalog

def words : List String := ["רב", "זביד", "שרא", "למיבעל", "בתחלה", "בשבת", "איכא", "דאמרי", "רב", "זביד", "גופיה", "בעל", "בתחלה", "בשבת"]

abbrev permittedBy (ruled practiced : Bool) := ruled || practiced

def inPassage (p : Person) : Bool :=
  if p = «rav-zevid» then decide ((words.drop 0).take 3 = ["רב", "זביד", "שרא"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav-zevid» = true ∧
     (words.drop 0).take 6 = ["רב", "זביד", "שרא", "למיבעל", "בתחלה", "בשבת"]) ∧
    (permittedBy true p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (r : Bool) :
    (inPassage «rav-zevid» = true ∧
     (words.drop 8).take 6 = ["רב", "זביד", "גופיה", "בעל", "בתחלה", "בשבת"]) ∧
    (permittedBy r true = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.RavZevidOnTheFirstIntercourse
