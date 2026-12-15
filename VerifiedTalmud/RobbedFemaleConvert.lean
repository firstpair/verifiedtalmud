import VerifiedTalmud.Catalog
/-! 109b:3–5. The inputs mark a male convert and the number of times restitution is mentioned. “Restitution” is stated twice, which adds the woman. The first flag marks a grown man, the second a minor. For a man one must find out whether he has kinsmen; a minor certainly has none. Rav Aharon, who answers Ravina, has no catalog entry. -/
namespace Talmud.RobbedFemaleConvert
open Catalog

def paragraph3 : List String := ["בעי", "רבינא", "גזל", "הגיורת", "מהו", "(במדבר", "ה,", "ו)", "איש", "אמר", "רחמנא", "ולא", "אשה", "או", "דלמא", "אורחיה", "דקרא", "הוא"]
def paragraph4 : List String := ["אמר", "ליה", "רב", "אהרן", "לרבינא", "תא", "שמע", "דתניא", "איש", "אין", "לי", "אלא", "איש", "אשה", "מנין", "כשהוא", "אומר", "(במדבר", "ה,", "ח)", "המושב", "הרי", "כאן", "שנים"]
def paragraph5 : List String := ["א\"כ", "מה", "ת\"ל", "איש", "איש", "אתה", "צריך", "לחזור", "אחריו", "אם", "יש", "לו", "גואלים", "אם", "לאו", "קטן", "אי", "אתה", "צריך", "לחזור", "אחריו", "בידוע", "שאין", "לו", "גואלין"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev covered (male : Bool) (restitutions : Nat) : Bool := male || decide (2 ≤ restitutions)
abbrev mustSearch (isMan isMinor : Bool) : Bool := isMan && !isMinor

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 0).take 2 = ["בעי", "רבינא"]) else
  false

theorem textualCase  :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 38).take 4 = ["המושב", "הרי", "כאן", "שנים"]) ∧
    (covered false 2 = true ∧ covered false 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m : Bool) :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 57).take 6 = ["קטן", "אי", "אתה", "צריך", "לחזור", "אחריו"]) ∧
    (mustSearch m true = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.RobbedFemaleConvert
