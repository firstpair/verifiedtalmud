import VerifiedTalmud.Catalog
/-! 44b:15–16. Count Rabbi Yishmael, Rabbi Akiva and Rabbi Ḥanina ben Antigonus. Let a word of n letters lose r and gain a. -/
namespace Talmud.ThreeReadingsOfTheBlemish
open Catalog

def paragraph15 : List String := ["גמ׳", "קשיא", "ליה", "לרבי", "ישמעאל", "הא", "חסר", "אשך", "מיבעי", "ליה", "תני", "שנמרחו", "אשכיו", "קשיא", "ליה", "לרבי", "עקיבא", "האי", "ממרוח", "אשך", "מיבעי", "ליה", "תני", "שהרוח", "באשכיו"]
def paragraph16 : List String := ["קשיא", "ליה", "לרבי", "חנינא", "בן", "אנטיגנוס", "האי", "רוח", "אשך", "מיבעי", "ליה", "תני", "שמראיו", "חשוכין", "קסבר", "גורעין", "ומוסיפין", "ודורשין"]

def words : List String := paragraph15 ++ paragraph16


def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 4).take 1 = ["ישמעאל"]) else
  if p = «rabbi-akiva» then decide ((words.drop 16).take 1 = ["עקיבא"]) else
  if p = «rabbi-hanina-b-antigonos» then decide ((words.drop 28).take 3 = ["חנינא", "בן", "אנטיגנוס"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-hanina-b-antigonos» = true ∧
     (words.drop 25).take 6 = ["קשיא", "ליה", "לרבי", "חנינא", "בן", "אנטיגנוס"]) ∧
    (a = 2 → b = 1 → a + b = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (n r a : Nat) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-hanina-b-antigonos» = true ∧
     (words.drop 39).take 4 = ["קסבר", "גורעין", "ומוסיפין", "ודורשין"]) ∧
    (r ≤ n → r = a → n - r + a = n) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ThreeReadingsOfTheBlemish
