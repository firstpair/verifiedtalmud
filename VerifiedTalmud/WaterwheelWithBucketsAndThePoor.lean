import VerifiedTalmud.Catalog
/-! 5:3:1. The first flag marks Rabbi Meir’s view, the second that the poor can still glean. He forbids it. The flags are as before. They permit it because it is possible for the poor to take their share anyway. The English “because it is impossible” reverses מפני שאיפשר. -/
namespace Talmud.WaterwheelWithBucketsAndThePoor
open Catalog

def words : List String := ["משנה:", "אֵין", "מְגַלְגְּלִין", "בְּטוֹפֵיחַ", "דִּבְרֵי", "רִבִּי", "מֵאִיר.", "וַחֲכָמִים", "מַתִּירִין", "מִפְּנֵי", "שֶׁאֵיפְשָׁר."]

abbrev permitted (meir possible : Bool) : Bool := !meir && possible

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 4).take 3 = ["דִּבְרֵי", "רִבִּי", "מֵאִיר."]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 1).take 3 = ["אֵין", "מְגַלְגְּלִין", "בְּטוֹפֵיחַ"]) ∧
    (permitted true p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 7).take 4 = ["וַחֲכָמִים", "מַתִּירִין", "מִפְּנֵי", "שֶׁאֵיפְשָׁר."]) ∧
    (permitted false p = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.WaterwheelWithBucketsAndThePoor
