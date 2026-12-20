import VerifiedTalmud.Catalog
/-! 98b:11. Both views give a cubit at the base. Use common units and model insertion only in one dimension, ignoring the disputed top width. Take the cut as total width removed. Compare a beam in a socket and a clasp in a loop as two independent fit tests. Assume fixed widths and no deformation. Extra allowance in one opening cannot cure a shortfall in the other. -/
namespace Talmud.TheBeamsAndTheirSockets
open Catalog

def words : List String := ["ת\"ר", "חרוצים", "היו", "קרשים", "וחלולים", "היו", "האדנים"]
def context98bp2 : List String := ["ת\"ר", "קרשים", "מלמטן", "עוביין", "אמה", "ומלמעלן", "כלין", "והולכין", "עד", "כאצבע", "שנאמר", "(שמות", "כו,", "כד)", "יהיו", "תמים", "על", "ראשו", "ולהלן", "הוא", "אומר", "(יהושע", "ג,", "טז)", "תמו", "נכרתו", "דברי", "רבי", "יהודה", "רבי", "נחמיה", "אומר", "כשם", "שמלמטן", "עוביין", "אמה", "כך", "מלמעלן", "עוביין", "אמה", "שנאמר", "יחדיו"]
def context99ap1 : List String := ["ונראין", "קרסין", "בלולאות", "ככוכבים", "ברקיע"]


def clearance (baseWidth cut opening : Nat) := decide (baseWidth - cut ≤ opening)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((context98bp2.drop 26).take 3 = ["דברי", "רבי", "יהודה"]) else
  if p = «rabbi-nehemiyah» then decide ((context98bp2.drop 29).take 3 = ["רבי", "נחמיה", "אומר"]) else
  false

theorem sharedBase (b c o : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-nehemiyah» = true ∧
     (context98bp2.drop 1).take 4 = ["קרשים", "מלמטן", "עוביין", "אמה"] ∧
     (words.drop 1).take 6 = ["חרוצים", "היו", "קרשים", "וחלולים", "היו", "האדנים"]) ∧
    (c ≤ b → (clearance b c o = true ↔ b ≤ c + o)) := by
  refine ⟨by decide, ?_⟩
  simp [clearance] <;> omega

theorem twoInterfaces (p s d c l : Nat) :
    ((context99ap1.drop 0).take 5 = ["ונראין", "קרסין", "בלולאות", "ככוכבים", "ברקיע"] ∧
     (words.drop 4).take 3 = ["וחלולים", "היו", "האדנים"]) ∧
    (p ≤ s → (clearance p 0 (s+d) = true ∧ (clearance c 0 l = false ↔ l < c))) := by
  refine ⟨by decide, ?_⟩
  simp [clearance] <;> omega

end Talmud.TheBeamsAndTheirSockets
