import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.SeventhEve
open Catalog
set_option autoImplicit false

def candidate (p : Person) (s t : Nat) := p=«rabbi-akiva» ∧ (s+6≤t ∧ t<s+7)

def attribution1 : List String := ["ר\"ע", "אומר", "מישאל", "ואלצפן", "היו", "שהיו", "עוסקין", "בנדב", "ואביהוא", "ר'", "יצחק", "אומר", "אם", "נושאי", "ארונו", "של", "יוסף", "היו", "כבר", "היו", "יכולין", "ליטהר", "אם", "מישאל", "ואלצפן", "היו", "יכולין", "היו", "ליטהר"]

def participant (p : Person) : Bool :=
  if p = «yitzhak-on-the-seventh-day» then decide ((attribution1.drop 9).take 2 = ["ר'", "יצחק"]) else
  if p = «mishael-of-uzziel» then decide ((attribution1.drop 1).take 2 = ["אומר", "מישאל"]) else
  if p = «elzaphan-of-uzziel» then decide ((attribution1.drop 3).take 3 = ["ואלצפן", "היו", "שהיו"]) else
  if p = «nadav» then decide ((attribution1.drop 7).take 1 = ["בנדב"]) else
  if p = «abihu» then decide ((attribution1.drop 8).take 1 = ["ואביהוא"]) else
  if p = «joseph» then decide ((attribution1.drop 15).take 2 = ["של", "יוסף"]) else
  false

theorem start (s t : Nat) (x : candidate «rabbi-akiva» s t) (y : t=14) : (participant «yitzhak-on-the-seventh-day» = true ∧
     participant «mishael-of-uzziel» = true ∧
     participant «elzaphan-of-uzziel» = true ∧
     participant «nadav» = true ∧
     participant «abihu» = true ∧
     participant «joseph» = true) ∧
    (s=8) := by
  refine ⟨by decide, ?_⟩
  unfold candidate at *
  grind

theorem exclude (s t : Nat) (x : s+7≤t) : (participant «yitzhak-on-the-seventh-day» = true ∧
     participant «mishael-of-uzziel» = true ∧
     participant «elzaphan-of-uzziel» = true ∧
     participant «nadav» = true ∧
     participant «abihu» = true ∧
     participant «joseph» = true) ∧
    (¬candidate «rabbi-akiva» s t ∧ ¬candidate «rabbi-akiva» s (t+1)) := by
  refine ⟨by decide, ?_⟩
  unfold candidate at *
  grind

end Talmud.SeventhEve
