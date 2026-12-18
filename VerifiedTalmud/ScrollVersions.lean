import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 13b:10. TRANSMISSION Compare the two reports of the eight prophetic books. A single scroll has no internal breaks between the eight books. The alternative has seven. -/
namespace Talmud.ScrollVersions
open Catalog

def consistent (report : Option Person) (breaks : Nat) :=
  (report = some «rabbi-yehudah-b-ilai» ∧ breaks = 0) ∨ (report = none ∧ breaks = 7)

def attribution10 : List String := ["ואמר", "רבי", "יהודה", "מעשה", "בביתוס", "בן", "זונין", "שהיו", "לו", "שמנה", "נביאים", "מדובקין", "כאחד", "על", "פי", "ר\"א", "בן", "עזריה", "ויש", "אומרים", "לא", "היו", "לו", "אלא", "אחד", "אחד", "בפני", "עצמו", "אמר", "רבי", "מעשה", "והביאו", "לפנינו", "תורה", "נביאים", "וכתובים", "מדובקים", "כאחד", "והכשרנום"]

def participant (p : Person) : Bool :=
  if p = «rabbi-elazar-b-azaryah» then decide ((attribution10.drop 15).take 3 = ["ר\"א", "בן", "עזריה"]) else
  if p = «boetius-b-zenon» then decide ((attribution10.drop 4).take 3 = ["בביתוס", "בן", "זונין"]) else
  if p = «rabi» then decide ((attribution10.drop 28).take 3 = ["אמר", "רבי", "מעשה"]) else
  false

theorem counts (p : Option Person) (n : Nat) (h : consistent p n) :
    (participant «rabbi-elazar-b-azaryah» = true ∧
     participant «boetius-b-zenon» = true ∧
     participant «rabi» = true) ∧
    ((n+1 = 1 ↔ p = some «rabbi-yehudah-b-ilai») ∧ (n+1 = 8 ↔ p = none)) := by
  refine ⟨by decide, ?_⟩
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide

theorem incompatible (n : Nat) : (participant «rabbi-elazar-b-azaryah» = true ∧
     participant «boetius-b-zenon» = true ∧
     participant «rabi» = true) ∧
    (¬(consistent (some «rabbi-yehudah-b-ilai») n ∧ consistent none n)) := by
  refine ⟨by decide, ?_⟩
  simp [consistent]; omega

theorem delta (a b : Nat) (h : consistent (some «rabbi-yehudah-b-ilai») a) (k : consistent none b) :
    (participant «rabbi-elazar-b-azaryah» = true ∧
     participant «boetius-b-zenon» = true ∧
     participant «rabi» = true) ∧
    ((b+1)-(a+1) = 7) := by
  refine ⟨by decide, ?_⟩
  simp [consistent] at h k; omega

end Talmud.ScrollVersions
