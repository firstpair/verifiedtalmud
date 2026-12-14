import VerifiedTalmud.Catalog
/-! 25b:10. The flags mark that they named Akko as their goal and that they parted at Keziv. Both together let them leave the bandits behind. The flags mark that they are his students and that an evil man harmed them. The bandits admit that no evil man ever harmed them. -/
namespace Talmud.AkivasStudentsAtKeziv
open Catalog

def words : List String := ["מעשה", "בתלמידי", "ר\"ע", "שהיו", "הולכים", "לכזיב", "פגעו", "בהן", "ליסטים", "אמרו", "להן", "לאן", "אתם", "הולכים", "אמרו", "להן", "לעכו", "כיון", "שהגיעו", "לכזיב", "פירשו", "אמרו", "להן", "תלמידי", "מי", "אתם", "אמרו", "להן", "תלמידי", "ר\"ע", "אמרו", "להן", "אשרי", "ר\"ע", "ותלמידיו", "שלא", "פגע", "בהן", "אדם", "רע", "מעולם"]

abbrev safe (misdirected separated : Bool) : Bool := misdirected && separated
abbrev praised (students metEvil : Bool) : Bool := students && !metEvil

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 0).take 3 = ["מעשה", "בתלמידי", "ר\"ע"]) else
  false

theorem textualCase (m s : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 14).take 6 = ["אמרו", "להן", "לעכו", "כיון", "שהגיעו", "לכזיב"]) ∧
    (safe m s = true ↔ m = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases s <;> decide

theorem consequence (s e : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 34).take 6 = ["ותלמידיו", "שלא", "פגע", "בהן", "אדם", "רע"]) ∧
    (praised s e = true ↔ s = true ∧ e = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases e <;> decide

end Talmud.AkivasStudentsAtKeziv
