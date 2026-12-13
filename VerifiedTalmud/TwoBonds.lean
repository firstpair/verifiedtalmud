import VerifiedTalmud.Catalog
/-! Yevamot 77a:5–6. SOURCE: Rava's reading of two verses.
MODEL: test only the ancestry objections described. Represent the
shared line through Ruth and the additional line through Naamah,
without identifying any other namesake. -/
namespace Talmud.TwoBonds
open Catalog

def pair : List String := ["רות", "המואביה", "ונעמה", "העמונית"]

def dependsOn (speaker king ancestor : Person) :=
  speaker=«rava» ∧ ((king=«king-david» ∧ ancestor=«ruth») ∨
    (king=«rehoboam» ∧ (ancestor=«ruth» ∨ ancestor=«naamah-the-ammonite»)))

def clear (sage king : Person) (ok : Person → Prop) :=
  ∀ p, dependsOn sage king p → ok p

theorem shared (a : Person) :
    dependsOn «rava» «king-david» a ∧ dependsOn «rava» «rehoboam» a ↔ a=«ruth» := by
  simp +decide [dependsOn]
  grind

theorem added (a : Person) :
    dependsOn «rava» «rehoboam» a ∧ ¬ dependsOn «rava» «king-david» a ↔ a=«naamah-the-ammonite» := by
  have ne : «naamah-the-ammonite» ≠ «ruth» := by decide
  simp +decide [dependsOn]
  grind

theorem david (ok : Person → Prop) : clear «rava» «king-david» ok ↔ ok «ruth» := by
  simp +decide [clear,dependsOn]

theorem royalPair (ok : Person → Prop) :
    clear «rava» «rehoboam» ok ↔ ok «ruth» ∧ ok «naamah-the-ammonite» := by
  simp +decide [clear,dependsOn]

theorem inclusion (ok : Person → Prop) (h : clear «rava» «rehoboam» ok) :
    clear «rava» «king-david» ok := (david ok).mpr ((royalPair ok).mp h).1

theorem distinction (ok : Person → Prop) :
    (clear «rava» «king-david» ok ∧ ¬ clear «rava» «rehoboam» ok) ↔ ok «ruth» ∧ ¬ ok «naamah-the-ammonite» := by
  rw [david,royalPair]
  grind

theorem strict :
    ∃ ok, clear «rava» «king-david» ok ∧ ¬ clear «rava» «rehoboam» ok := by
  exact ⟨(· = «ruth»),(distinction _).mpr ⟨rfl,by decide⟩⟩

end Talmud.TwoBonds
