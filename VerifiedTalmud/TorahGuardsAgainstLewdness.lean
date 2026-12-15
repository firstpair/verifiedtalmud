import VerifiedTalmud.Catalog
/-! 17b:2–3. The flags mark that a person studies Torah and that he faces lewdness. Whoever faces lewdness is protected only by the Torah he studies. Same flags. From lewdness the Torah will guard you: one who studies is protected in every case. -/
namespace Talmud.TorahGuardsAgainstLewdness
open Catalog

def paragraph2 : List String := ["א\"ל", "מנא", "לך", "הא", "א\"ל", "(משלי", "ב,", "יא)", "מזמה", "תשמור", "עלך", "תבונה", "תנצרכה"]
def paragraph3 : List String := ["א\"ל", "רבנן", "לרבא", "מאי", "מזימה", "אילימא", "תורה", "דכתיב", "בה", "זימה", "ומתרגמינן", "עצת", "חטאין", "וכתיב", "(ישעיהו", "כח,", "כט)", "הפליא", "עצה", "הגדיל", "תושיה", "אי", "הכי", "זימה", "מבעי", "ליה", "ה\"ק", "מדבר", "זימה", "תשמור", "עליך", "תורה", "תנצרכה"]

def words : List String := paragraph2 ++ paragraph3
abbrev protects (studiesTorah facesLewdness : Bool) : Bool := studiesTorah || !facesLewdness

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 15).take 1 = ["לרבא"]) else
  false

theorem textualCase (t f : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 8).take 3 = ["מזמה", "תשמור", "עלך"]) ∧
    (f = true → protects t f = true → t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases f <;> decide

theorem consequence (f : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 40).take 5 = ["מדבר", "זימה", "תשמור", "עליך", "תורה"]) ∧
    (protects true f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.TorahGuardsAgainstLewdness
