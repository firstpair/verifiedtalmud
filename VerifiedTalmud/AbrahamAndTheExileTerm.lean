import VerifiedTalmud.Catalog
/-! 32a:14. Rabbi Abbahu transmits an answer about Abraham that specifies both the 210-year term and the recruitment of scholars. The full account fixes a unique duration. The duration is given before the question of cause. The duration alone does not imply that Abraham recruited scholars. The teacher supplies this as a separate premise. -/
namespace Talmud.AbrahamAndTheExileTerm
open Catalog

def words : List String := ["אמר", "רבי", "אבהו", "אמר", "רבי", "אלעזר", "מפני", "מה", "נענש", "אברהם", "אבינו", "ונשתעבדו", "בניו", "למצרים", "מאתיים", "ועשר", "שנים", "מפני", "שעשה", "אנגרייא", "בתלמידי", "חכמים", "שנאמר", "וירק", "את", "חניכיו", "ילידי", "ביתו", "(בראשית", "יד,", "יד)"]

def response (recruited : Bool) (years : Nat) := recruited = true ∧ years = 210

def inPassage (p : Person) : Bool :=
  if p = «abraham» then decide ((words.drop 9).take 1 = ["אברהם"]) else
  if p = «rabbi-abahu» then decide ((words.drop 1).take 2 = ["רבי", "אבהו"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 4).take 2 = ["רבי", "אלעזר"]) else
  false

theorem textualCase (b c : Bool) (y z : Nat) :
    (inPassage «abraham» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 11).take 6 = ["ונשתעבדו", "בניו", "למצרים", "מאתיים", "ועשר", "שנים"] ∧
     (words.drop 17).take 5 = ["מפני", "שעשה", "אנגרייא", "בתלמידי", "חכמים"]) ∧
    (response b y → response c z → y = z) := by
  refine ⟨by decide, ?_⟩
  exact fun h g => h.2.trans g.2.symm

theorem consequence  :
    (inPassage «abraham» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 6).take 5 = ["מפני", "מה", "נענש", "אברהם", "אבינו"] ∧
     (words.drop 17).take 5 = ["מפני", "שעשה", "אנגרייא", "בתלמידי", "חכמים"]) ∧
    (¬ (∀ recruited : Bool, ∀ n, n = 210 → response recruited n)) := by
  refine ⟨by decide, ?_⟩
  intro h
  have g := (h false 210 rfl).1
  contradiction

end Talmud.AbrahamAndTheExileTerm
