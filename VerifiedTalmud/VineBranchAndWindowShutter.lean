import VerifiedTalmud.Catalog
/-! 125b:1–2. The first flag marks a branch tied to the pitcher, the second Shabbat. Tied, it is part of the vessel and may be used. The first flag marks Rabbi Eliezer’s view, the second a shutter tied and hanging. ר״א in this Mishnah is read as Rabbi Eliezer, as the English has it; he permits only a tied and hanging shutter, the Sages permit either way. -/
namespace Talmud.VineBranchAndWindowShutter
open Catalog

def paragraph1 : List String := ["זמורה", "שהיא", "קשורה", "בטפיח", "ממלאין", "בה", "בשבת"]
def paragraph2 : List String := ["פקק", "החלון", "ר\"א", "אומר", "בזמן", "שהוא", "קשור", "ותלוי", "פוקקין", "בו", "ואם", "לאו", "אין", "פוקקין", "בו", "וחכ\"א", "בין", "כך", "ובין", "כך", "פוקקין", "בו:"]

def words : List String := paragraph1 ++ paragraph2
abbrev mayDraw (tied onShabbat : Bool) : Bool := tied || !onShabbat
abbrev mayShutter (eliezerView tiedAndHanging : Bool) : Bool := !eliezerView || tiedAndHanging

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 9).take 2 = ["ר\"א", "אומר"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 0).take 7 = ["זמורה", "שהיא", "קשורה", "בטפיח", "ממלאין", "בה", "בשבת"]) ∧
    (mayDraw true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 11).take 6 = ["בזמן", "שהוא", "קשור", "ותלוי", "פוקקין", "בו"]) ∧
    (mayShutter true t = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.VineBranchAndWindowShutter
