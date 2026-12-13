import VerifiedTalmud.Catalog
/-! 15b:18. Rabbi Yehoshua argues from different dishes to different offerings. In a model in which either distinction suffices, a change of offering makes a difference only when the dishes do not already distinguish the portions. If each of five offerings can produce at most one count here, and changing from five dishes to five offerings cannot reduce the count, exactly five counts follow even during one lapse. -/
namespace Talmud.YehoshuaAndTheFiveDishes
open Catalog

def words : List String := ["אמר", "ר'", "יהושע", "שמעתי", "באוכל", "מזבח", "אחד", "מחמשה", "תמחויין", "בהעלם", "אחת", "שחייב", "על", "כל", "אחת", "ואחת", "משום", "מעילה", "ורואה", "אני", "שהדברים", "ק\"ו", "מה", "מזבח", "אחד", "שאין", "גופין", "מוחלקין", "חייב", "על", "כל", "אחת", "ואחת", "משום", "תמחויין", "מוחלקין", "חמשה", "זבחים", "דגופין", "מוחלקין", "לא", "כל", "שכן"]

def separates (dish body : Bool) := dish || body

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 2).take 1 = ["יהושע"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 5).take 4 = ["מזבח", "אחד", "מחמשה", "תמחויין"] ∧
     (words.drop 34).take 2 = ["תמחויין", "מוחלקין"] ∧
     (words.drop 36).take 4 = ["חמשה", "זבחים", "דגופין", "מוחלקין"]) ∧
    (separates d true ≠ separates d false ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d n : Nat) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 9).take 7 = ["בהעלם", "אחת", "שחייב", "על", "כל", "אחת", "ואחת"] ∧
     (words.drop 36).take 7 = ["חמשה", "זבחים", "דגופין", "מוחלקין", "לא", "כל", "שכן"]) ∧
    (d = 5 → d ≤ n → n ≤ 5 → n = 5 ∧ n - 1 = 4) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.YehoshuaAndTheFiveDishes
