import VerifiedTalmud.Catalog
/-! 1:5:5. The first flag marks coarse bran mixed in, the second any other feature of the loaf. Bran alone defines it. The flags are as before; without bran it is not dog dough on this definition. -/
namespace Talmud.CoarseBranMakesDogDough
open Catalog

def words : List String := ["אֵיזֶהוּ", "עִיסַּת", "כְּלָבִים", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "אָמַר", "כָּל", "שֶׁעִירֶב", "בָּהּ", "מוּרְסָן."]

abbrev dogDough (coarseBran shaped : Bool) := coarseBran || (coarseBran && shaped)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 3).take 5 = ["רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "אָמַר"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 8).take 4 = ["כָּל", "שֶׁעִירֶב", "בָּהּ", "מוּרְסָן."]) ∧
    (dogDough true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 0).take 3 = ["אֵיזֶהוּ", "עִיסַּת", "כְּלָבִים"]) ∧
    (dogDough false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.CoarseBranMakesDogDough
