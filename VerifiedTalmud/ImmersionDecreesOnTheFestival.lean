import VerifiedTalmud.Catalog
/-! 18a:1–2. Abaye asks about a pit in one’s courtyard; Rabba answers that it was forbidden for the sake of a pit in the public domain. The flags mark the decree and a pit in the courtyard. On a Festival carrying is permitted, yet immersion was forbidden for the sake of Shabbat. The flags mark the Shabbat prohibition and the decree extending it. -/
namespace Talmud.ImmersionDecreesOnTheFestival
open Catalog

def paragraph1 : List String := ["שמא", "יטלנו", "בידו", "ויעבירנו", "ארבע", "אמות", "ברשות", "הרבים", "א\"ל", "אביי", "יש", "לו", "בור", "בחצירו", "מאי", "איכא", "למימר", "א\"ל", "גזירה", "בור", "בחצרו", "אטו", "בור", "ברשות", "הרבים"]
def paragraph2 : List String := ["התינח", "שבת", "ביו\"ט", "מאי", "איכא", "למימר", "גזרו", "יו\"ט", "אטו", "שבת"]

def words : List String := paragraph1 ++ paragraph2
abbrev forbidCourtyard (publicPitDecree courtyardPit : Bool) := publicPitDecree || !courtyardPit
abbrev forbidOnFestival (shabbatRule festivalDecree : Bool) := shabbatRule && festivalDecree

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 8).take 3 = ["א\"ל", "אביי", "יש"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 18).take 7 = ["גזירה", "בור", "בחצרו", "אטו", "בור", "ברשות", "הרבים"]) ∧
    (forbidCourtyard true c = true ∧ forbidCourtyard false c = !c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (d : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 31).take 4 = ["גזרו", "יו\"ט", "אטו", "שבת"]) ∧
    (forbidOnFestival true d = d ∧ forbidOnFestival false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.ImmersionDecreesOnTheFestival
