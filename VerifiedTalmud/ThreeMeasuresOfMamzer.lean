import VerifiedTalmud.Catalog
/-! 74b:10–11. Rate a bare prohibition 1, karet 2 and court execution 3: Rabbi Akiva sets the threshold at the first, Shimon HaTimni at the second, Rabbi Yehoshua at the third. Yes for Shimon HaTimni, whom the halakha follows; not for Rabbi Yehoshua, whose view the third flag marks. -/
namespace Talmud.ThreeMeasuresOfMamzer
open Catalog

def paragraph10 : List String := ["מאי", "קמ\"ל", "תנינא", "איזהו", "ממזר", "כל", "שהוא", "(דברים", "כג,", "ג)", "בלא", "יבא", "דברי", "ר'", "עקיבא"]
def paragraph11 : List String := ["שמעון", "התימני", "אומר", "כל", "שחייבין", "עליו", "כרת", "בידי", "שמים", "והלכה", "כדבריו", "ר'", "יהושע", "אומר", "כל", "שחייבין", "עליו", "מיתת", "ב\"ד"]

def words : List String := paragraph10 ++ paragraph11
abbrev mamzer (karet courtDeath strictestView : Bool) := courtDeath || (karet && !strictestView)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 14).take 1 = ["עקיבא"]) else
  if p = «shimon-hatimni» then decide ((words.drop 15).take 2 = ["שמעון", "התימני"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 27).take 2 = ["יהושע", "אומר"]) else
  false

theorem textualCase (akiva timni yehoshua : Nat) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «shimon-hatimni» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 3).take 4 = ["איזהו", "ממזר", "כל", "שהוא"] ∧
     (words.drop 10).take 2 = ["בלא", "יבא"]) ∧
    (akiva = 1 → timni = 2 → yehoshua = 3 → akiva < timni ∧ timni < yehoshua) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (s : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «shimon-hatimni» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 18).take 8 = ["כל", "שחייבין", "עליו", "כרת", "בידי", "שמים", "והלכה", "כדבריו"]) ∧
    (mamzer true false s = !s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ThreeMeasuresOfMamzer
