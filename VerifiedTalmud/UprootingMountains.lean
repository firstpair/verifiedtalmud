import VerifiedTalmud.Catalog
/-! 24a:6–9. The flags mark the litigant’s objection and a witness who testifies alone. Reish Lakish and Rabbi Meir are abbreviated in this span and are not linked. Ulla’s praise of the speaker raises the question; the reply that the other uproots mountains of mountains removes it. The Ravina who replies is not linked. -/
namespace Talmud.UprootingMountains
open Catalog

def paragraph6 : List String := ["גופא", "אמר", "ר\"ל", "פה", "קדוש", "יאמר", "דבר", "זה", "תני", "עדו"]
def paragraph7 : List String := ["איני", "והאמר", "עולא", "הרואה", "את", "ר\"ל", "בבית", "המדרש", "כאילו", "עוקר", "הרים", "וטוחנן", "זה", "בזה"]
def paragraph8 : List String := ["אמר", "רבינא", "והלא", "כל", "הרואה", "ר\"מ", "בבית", "המדרש", "כאילו", "עוקר", "הרי", "הרים", "וטוחנן", "זה", "בזה"]
def paragraph9 : List String := ["הכי", "קאמר", "בא", "וראה", "כמה", "מחבבין", "זה", "את", "זה"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9
abbrev disqualifies (objects witnessAlone : Bool) := objects && witnessAlone
abbrev difficulty (speakerSharp otherGreater : Bool) := speakerSharp && !otherGreater

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 11).take 3 = ["והאמר", "עולא", "הרואה"]) else
  false

theorem textualCase (o a : Bool) :
    (inPassage «ulla» = true ∧
     (words.drop 3).take 7 = ["פה", "קדוש", "יאמר", "דבר", "זה", "תני", "עדו"]) ∧
    (disqualifies o a = true ↔ (o = true ∧ a = true)) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases a <;> decide

theorem consequence (s g : Bool) :
    (inPassage «ulla» = true ∧
     (words.drop 32).take 7 = ["כאילו", "עוקר", "הרי", "הרים", "וטוחנן", "זה", "בזה"]) ∧
    (difficulty s g = true ↔ (s = true ∧ g = false)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases g <;> decide

end Talmud.UprootingMountains
