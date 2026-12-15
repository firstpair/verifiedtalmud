import VerifiedTalmud.Catalog
/-! 64a:12. The first flag marks property taken from a convert’s ownerless estate, the second that he bought a Torah scroll with it. Such property stays with him if he buys a Torah scroll; Rav Sheshet then adds a further statement. The flags are as before. The question is asked only about one who seized a convert’s estate; other property is not at risk. -/
namespace Talmud.TorahScrollFromAConvertsEstate
open Catalog

def words : List String := ["פתח", "אידך", "ואמר", "המחזיק", "בנכסי", "הגר", "מה", "יעשה", "ויתקיימו", "בידו", "יקח", "בהן", "ספר", "תורה", "אמר", "רב", "ששת:", "אפילו"]

abbrev keeps (convertsEstate boughtScroll : Bool) : Bool := !convertsEstate || boughtScroll

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 15).take 2 = ["רב", "ששת:"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 10).take 4 = ["יקח", "בהן", "ספר", "תורה"]) ∧
    (keeps true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 3).take 3 = ["המחזיק", "בנכסי", "הגר"]) ∧
    (keeps false s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TorahScrollFromAConvertsEstate
