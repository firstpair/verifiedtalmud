import VerifiedTalmud.Catalog
/-! 102a:7. The verse reports Jeroboam’s departure. A model with absence on the departure day and presence later separates a literal departure from the stronger gloss. Rabbi Ḥanina bar Pappa’s interpretation excludes return. If a day belongs to the earlier period of residence it precedes the final departure. -/
namespace Talmud.JeroboamLeavesJerusalemsDestiny
open Catalog

def words : List String := ["(מלכים", "א", "יא,", "כט)", "וירבעם", "יצא", "מירושלים", "אמר", "ר'", "חנינא", "בר", "פפא", "שיצא", "מפיתקה", "של", "ירושלים"]

abbrev finalExit828 (present : Nat → Prop) (exitDay : Nat) := ∀ d, exitDay ≤ d → ¬ present d

def inPassage (p : Person) : Bool :=
  if p = «yerovam-(son-of-nebat)» then decide ((words.drop 4).take 1 = ["וירבעם"]) else
  if p = «rabbi-hanina-b-pappa» then decide ((words.drop 9).take 3 = ["חנינא", "בר", "פפא"]) else
  false

theorem textualCase  :
    (inPassage «yerovam-(son-of-nebat)» = true ∧
     inPassage «rabbi-hanina-b-pappa» = true ∧
     (words.drop 4).take 8 = ["וירבעם", "יצא", "מירושלים", "אמר", "ר'", "חנינא", "בר", "פפא"]) ∧
    (∃ p : Nat → Prop, ¬ p 0 ∧ ¬ finalExit828 p 0) := by
  refine ⟨by decide, ?_⟩
  exact ⟨fun d => d = 1, by decide, fun h => h 1 (by decide) rfl⟩

theorem consequence (p : Nat → Prop) (d e : Nat) :
    (inPassage «yerovam-(son-of-nebat)» = true ∧
     inPassage «rabbi-hanina-b-pappa» = true ∧
     (words.drop 12).take 4 = ["שיצא", "מפיתקה", "של", "ירושלים"]) ∧
    (finalExit828 p e → p d → d < e) := by
  refine ⟨by decide, ?_⟩
  intro h hd
  exact Nat.lt_of_not_ge (fun le => h d le hd)

end Talmud.JeroboamLeavesJerusalemsDestiny
