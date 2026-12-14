import VerifiedTalmud.Catalog
/-! 52b:14–15. Measure the leaven and the vessel in the same unit. The leaven is assumed not to exceed the vessel. A true flag marks an ordinary meal offering, apart from the stated leavened exceptions. -/
namespace Talmud.LeavenInTheMeasure
open Catalog

def paragraph14 : List String := ["ר'", "יהודה", "אומר", "אף", "היא", "אינה", "מן", "המובחר", "אלא", "מביא", "את", "השאור", "ונותנו", "לתוך", "המדה", "וממלא", "את", "המדה", "אמרו", "לו", "אף", "היא", "היתה", "חסרה", "או", "יתרה:"]
def paragraph15 : List String := ["גמ׳", "בעא", "מיניה", "רבי", "פרידא", "מרבי", "אמי", "מנין", "לכל", "המנחות", "שהן", "באות", "מצה", "מנלן", "דכתיב", "בה", "כתיב", "בה", "דלא", "כתיב", "בה", "כתיב", "בה"]

def words : List String := paragraph14 ++ paragraph15
abbrev unleavened (general : Bool) := general

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 1).take 1 = ["יהודה"]) else
  if p = «rabbi-perida» then decide ((words.drop 30).take 1 = ["פרידא"]) else
  if p = «rabbi-ammi» then decide ((words.drop 32).take 1 = ["אמי"]) else
  false

theorem textualCase (leaven full : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-perida» = true ∧
     inPassage «rabbi-ammi» = true ∧
     (words.drop 12).take 6 = ["ונותנו", "לתוך", "המדה", "וממלא", "את", "המדה"]) ∧
    (leaven ≤ full → leaven + (full - leaven) = full) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (g : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-perida» = true ∧
     inPassage «rabbi-ammi» = true ∧
     (words.drop 33).take 6 = ["מנין", "לכל", "המנחות", "שהן", "באות", "מצה"]) ∧
    (unleavened g = true ↔ g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.LeavenInTheMeasure
