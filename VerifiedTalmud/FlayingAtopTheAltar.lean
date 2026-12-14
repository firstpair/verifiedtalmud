import VerifiedTalmud.Catalog
/-! 85a:12–13. The first flag marks a fit offering, the second that it lies atop the altar. The latter clause speaks of a fit offering and teaches that it is flayed and cut atop the altar. The first flag marks that the blood was sprinkled, the second that the flesh was fit for a moment. Rabbi Elazar son of Rabbi Shimon gives the hide to the priests once the blood has been sprinkled. -/
namespace Talmud.FlayingAtopTheAltar
open Catalog

def paragraph12 : List String := ["סיפא", "אתאן", "לכשרה", "ומאי", "קמשמע", "לן", "דיש", "הפשט", "ונתוח", "בראש", "המזבח"]
def paragraph13 : List String := ["ולמאן", "דאמר", "אין", "הפשט", "ונתוח", "בראש", "המזבח", "מאי", "איכא", "למימר", "הכא", "במאי", "עסקינן", "כגון", "שהיתה", "לו", "שעת", "הכושר", "ונפסלה", "ורבי", "אלעזר", "ברבי", "שמעון", "היא", "דאמר", "כיון", "שנזרק", "הדם", "והורצה", "בשר", "שעה", "אחת", "יפשיטנה", "ועורה", "לכהנים"]

def words : List String := paragraph12 ++ paragraph13
abbrev flayedAtop (fitOffering onAltar : Bool) : Bool := fitOffering && onAltar
abbrev hideToPriests (bloodSprinkled fitForAMoment : Bool) : Bool := bloodSprinkled && fitForAMoment

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-shimon» then decide ((words.drop 31).take 4 = ["אלעזר", "ברבי", "שמעון", "היא"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 6).take 5 = ["דיש", "הפשט", "ונתוח", "בראש", "המזבח"]) ∧
    (flayedAtop true o = o) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 36).take 10 = ["כיון", "שנזרק", "הדם", "והורצה", "בשר", "שעה", "אחת", "יפשיטנה", "ועורה", "לכהנים"]) ∧
    (hideToPriests true f = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.FlayingAtopTheAltar
