import VerifiedTalmud.Catalog
/-! 57b:17–19. The flags mark entry into the wedding canopy and consummation. Gentile law recognizes a woman as married only after intercourse with her husband. Plain Rabbi Ḥanina is taken as Rabbi Ḥanina bar Ḥama by convention. A gentile who has intercourse with a Jewish woman who entered the canopy but was not yet with her husband is judged by our law, since their law has no such category. -/
namespace Talmud.MarriedWomanForGentiles
open Catalog

def paragraph17 : List String := ["אבל", "אשת", "איש", "בדינא", "דידהו", "דיינינן", "להו", "והתניא", "בא", "על", "נערה", "המאורסה", "נידון", "בסקילה", "על", "אשת", "איש", "נידון", "בחנק", "ואי", "בדינא", "דידהו", "סייף", "הוא"]
def paragraph18 : List String := ["אמר", "רב", "נחמן", "בר", "יצחק", "מאי", "אשת", "איש", "דקתני", "כגון", "שנכנסה", "לחופה", "ולא", "נבעלה", "דלדידהו", "לית", "להו", "דיינינן", "להו", "בדינא", "דידן"]
def paragraph19 : List String := ["דתני", "ר'", "חנינא", "בעולת", "בעל", "יש", "להן", "נכנסה", "לחופה", "ולא", "נבעלה", "אין", "להן"]

def words : List String := paragraph17 ++ paragraph18 ++ paragraph19
abbrev marriedForThem (canopy consummated : Bool) : Bool := consummated
abbrev judgedByOurLaw (canopy consummated : Bool) : Bool := canopy && !consummated

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 26).take 3 = ["נחמן", "בר", "יצחק"]) else
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 47).take 1 = ["חנינא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 48).take 10 = ["בעולת", "בעל", "יש", "להן", "נכנסה", "לחופה", "ולא", "נבעלה", "אין", "להן"]) ∧
    (marriedForThem c true = true ∧ marriedForThem true false = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 33).take 5 = ["כגון", "שנכנסה", "לחופה", "ולא", "נבעלה"]) ∧
    (judgedByOurLaw true false = true ∧ judgedByOurLaw c true = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.MarriedWomanForGentiles
