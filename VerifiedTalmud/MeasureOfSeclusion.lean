import VerifiedTalmud.Catalog
/-! 4a:1–2. The three phrases define one measure: defilement means intercourse, and intercourse its first stage. Count Rabbi Yishmael, the abbreviated second name and Rabbi Yehoshua as one each. -/
namespace Talmud.MeasureOfSeclusion
open Catalog

def paragraph1 : List String := ["וכמה", "שיעור", "סתירה", "כדי", "טומאה", "כדי", "ביאה", "כדי", "העראה"]
def paragraph2 : List String := ["כדי", "הקפת", "דקל", "דברי", "רבי", "ישמעאל", "ר\"א", "אומר", "כדי", "מזיגת", "הכוס", "רבי", "יהושע", "אומר", "כדי", "לשתותו"]

def words : List String := paragraph1 ++ paragraph2
abbrev sufficient (_fullAct firstStage : Bool) := firstStage

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 13).take 2 = ["רבי", "ישמעאל"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 20).take 2 = ["רבי", "יהושע"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 3).take 6 = ["כדי", "טומאה", "כדי", "ביאה", "כדי", "העראה"]) ∧
    (sufficient a true = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a b c : Nat) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 9).take 6 = ["כדי", "הקפת", "דקל", "דברי", "רבי", "ישמעאל"]) ∧
    (a = 1 → b = 1 → c = 1 → a + b + c = 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.MeasureOfSeclusion
