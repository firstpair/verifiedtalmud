import VerifiedTalmud.Catalog
/-! 33a:8. A sliver from the pile before him may be taken to pick his teeth. The first flag marks gathering from the courtyard, the second Rabbi Eliezer’s view, for whom everything in the courtyard is prepared. He may gather only from what is before him and light it, not from the courtyard. -/
namespace Talmud.SliverToPickTheTeeth
open Catalog

def words : List String := ["מתני׳", "ר'", "אליעזר", "אומר", "נוטל", "אדם", "קיסם", "משלפניו", "לחצוץ", "בו", "שיניו", "ומגבב", "מן", "החצר", "ומדליק", "שכל", "מה", "שבחצר", "מוכן", "הוא", "וחכמים", "אומרים", "מגבב", "משלפניו", "ומדליק"]

abbrev mayGather (fromCourtyard eliezer : Bool) : Bool := !fromCourtyard || eliezer

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 1).take 2 = ["ר'", "אליעזר"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 4).take 7 = ["נוטל", "אדם", "קיסם", "משלפניו", "לחצוץ", "בו", "שיניו"]) ∧
    (mayGather false e = true ∧ mayGather true true = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 20).take 5 = ["וחכמים", "אומרים", "מגבב", "משלפניו", "ומדליק"]) ∧
    (mayGather true false = false ∧ mayGather false r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.SliverToPickTheTeeth
