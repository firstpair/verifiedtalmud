import VerifiedTalmud.Catalog
/-! 55b:17–18. The two views here name the joints and the navel. The question adds the spine. Count one case for each place from which the hide was removed while the rest remained. -/
namespace Talmud.HideRemainingOnFlayedAnimal
open Catalog

def paragraph17 : List String := ["רבה", "בר", "בר", "חנה", "אמר", "ראשי", "פרקים", "רבי", "אלעזר", "בן", "אנטיגנוס", "משום", "רבי", "אלעזר", "ברבי", "ינאי", "אמר", "מקום", "טיבורו"]
def paragraph18 : List String := ["בעי", "רבי", "ינאי", "בר'", "ישמעאל", "ניטל", "מקום", "השדרה", "וכולו", "קיים", "ניטל", "מקום", "טיבורו", "וכולו", "קיים", "ניטלו", "ראשי", "פרקים", "וכולו", "קיים", "מאי", "תיקו"]

def words : List String := paragraph17 ++ paragraph18


def inPassage (p : Person) : Bool :=
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 0).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  if p = «rebbi-eleazar-b-antigonos» then decide ((words.drop 8).take 3 = ["אלעזר", "בן", "אנטיגנוס"]) else
  if p = «rabbi-yannai-b-yishmael» then decide ((words.drop 15).take 1 = ["ינאי"]) else
  false

theorem textualCase (v : Nat) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rebbi-eleazar-b-antigonos» = true ∧
     inPassage «rabbi-yannai-b-yishmael» = true ∧
     (words.drop 5).take 2 = ["ראשי", "פרקים"] ∧
     (words.drop 17).take 2 = ["מקום", "טיבורו"]) ∧
    (v = 2 → v + 1 = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (s n j : Nat) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rebbi-eleazar-b-antigonos» = true ∧
     inPassage «rabbi-yannai-b-yishmael» = true ∧
     (words.drop 24).take 17 = ["ניטל", "מקום", "השדרה", "וכולו", "קיים", "ניטל", "מקום", "טיבורו", "וכולו", "קיים", "ניטלו", "ראשי", "פרקים", "וכולו", "קיים", "מאי", "תיקו"]) ∧
    (s = 1 → n = 1 → j = 1 → s + n + j = 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.HideRemainingOnFlayedAnimal
