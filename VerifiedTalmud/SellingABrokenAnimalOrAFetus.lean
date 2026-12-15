import VerifiedTalmud.Catalog
/-! 2a:7–8. The flags mark that we follow Rabbi Yehuda and that the animal is broken and cannot work. He permits it. Ben Beteira, who permits a horse, is left unnamed: the catalog has several Ben Beteiras and the text does not say which. The flags mark that Rabbi Yehuda’s reason is that the animal cannot work and that being unable to work is normal for a fetus. If his reason is the inability to work, a fetus is like a broken animal; but if what matters is that breaking is abnormal, a fetus, whose state is normal, is not. -/
namespace Talmud.SellingABrokenAnimalOrAFetus
open Catalog

def paragraph7 : List String := ["תנן", "התם", "ר'", "יהודה", "מתיר", "בשבורה", "בן", "בתירא", "מתיר", "בסוס"]
def paragraph8 : List String := ["איבעיא", "להו", "עובר", "מה", "לי", "א\"ר", "יהודה", "טעמא", "דר'", "יהודה", "התם", "דשרי", "משום", "דשבורה", "עובר", "נמי", "שבור", "הוא", "או", "דלמא", "שבורה", "לאו", "היינו", "אורחיה", "אבל", "עובר", "כיון", "דהיינו", "אורחיה", "לאו", "שבור", "הוא"]

def words : List String := paragraph7 ++ paragraph8
abbrev maySellLarge (yehudahView broken : Bool) : Bool := yehudahView && broken
abbrev permitsFetus (brokenReason fetusNormal : Bool) : Bool := brokenReason && !fetusNormal

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 2).take 2 = ["ר'", "יהודה"]) else
  false

theorem textualCase (y b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 2).take 4 = ["ר'", "יהודה", "מתיר", "בשבורה"]) ∧
    (maySellLarge y b = true ↔ y = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> cases b <;> decide

theorem consequence (r n : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 28).take 6 = ["או", "דלמא", "שבורה", "לאו", "היינו", "אורחיה"]) ∧
    (permitsFetus r n = true ↔ r = true ∧ n = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases n <;> decide

end Talmud.SellingABrokenAnimalOrAFetus
