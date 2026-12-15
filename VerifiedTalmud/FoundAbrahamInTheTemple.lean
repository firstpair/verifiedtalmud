import VerifiedTalmud.Catalog
/-! 53b:5. The flag marks the time of destruction. Rabbi Yitzḥak says God found Abraham standing in the Temple. The flag marks that he stands in the Temple. God asks Abraham, “What has My beloved to do in My house?” -/
namespace Talmud.FoundAbrahamInTheTemple
open Catalog

def words : List String := ["א\"ר", "יצחק", "בשעה", "שחרב", "בית", "המקדש", "מצאו", "הקב\"ה", "לאברהם", "שהיה", "עומד", "בבית", "המקדש", "אמר", "לו", "מה", "לידידי", "בביתי"]

abbrev foundInTemple (p : Person) (destroyed : Bool) : Bool := destroyed && decide (p = «abraham»)
abbrev calledBeloved (p : Person) (inTemple : Bool) : Bool := inTemple && decide (p = «abraham»)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 0).take 2 = ["א\"ר", "יצחק"]) else
  if p = «abraham» then decide ((words.drop 8).take 1 = ["לאברהם"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     inPassage «abraham» = true ∧
     (words.drop 6).take 7 = ["מצאו", "הקב\"ה", "לאברהם", "שהיה", "עומד", "בבית", "המקדש"]) ∧
    (foundInTemple «abraham» d = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     inPassage «abraham» = true ∧
     (words.drop 15).take 3 = ["מה", "לידידי", "בביתי"]) ∧
    (calledBeloved «abraham» t = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.FoundAbrahamInTheTemple
