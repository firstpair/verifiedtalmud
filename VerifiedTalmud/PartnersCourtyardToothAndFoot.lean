import VerifiedTalmud.Catalog
/-! 13b:18–19. The flag marks a courtyard owned jointly. Avimi, cited by Rav Ḥisda, makes him liable there. The flag marks a courtyard owned jointly. Rabbi Elazar exempts there, and liability remains elsewhere. -/
namespace Talmud.PartnersCourtyardToothAndFoot
open Catalog

def paragraph18 : List String := ["אמר", "רב", "חסדא", "אמר", "אבימי", "חצר", "השותפין", "חייב", "בה", "על", "השן", "ועל", "הרגל", "והכי", "קאמר", "חוץ", "מרשות", "המיוחדת", "למזיק", "דפטור", "ורשות", "הניזק", "והמזיק", "כשהזיק", "חב", "המזיק"]
def paragraph19 : List String := ["ור'", "אלעזר", "אמר", "פטור", "על", "השן", "ועל", "הרגל", "והכי", "קאמר", "חוץ", "מרשות", "המיוחדת", "למזיק", "ורשות", "הניזק", "והמזיק", "נמי", "פטור", "וכשהזיק", "חב", "המזיק", "לאתויי", "קרן"]

def words : List String := paragraph18 ++ paragraph19
abbrev liableToothFoot (p : Person) (jointYard : Bool) : Bool := if p = «rabbi-elazar-b-pedat» then !jointYard else true

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 0).take 4 = ["אמר", "רב", "חסדא", "אמר"]) else
  if p = «avimi» then decide ((words.drop 2).take 3 = ["חסדא", "אמר", "אבימי"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 26).take 4 = ["ור'", "אלעזר", "אמר", "פטור"]) else
  false

theorem textualCase (j : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «avimi» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 5).take 8 = ["חצר", "השותפין", "חייב", "בה", "על", "השן", "ועל", "הרגל"]) ∧
    (liableToothFoot «avimi» j = true) := by
  refine ⟨by decide, ?_⟩
  cases j <;> decide

theorem consequence (j : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «avimi» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 29).take 5 = ["פטור", "על", "השן", "ועל", "הרגל"]) ∧
    (liableToothFoot «rabbi-elazar-b-pedat» j = !j) := by
  refine ⟨by decide, ?_⟩
  cases j <;> decide

end Talmud.PartnersCourtyardToothAndFoot
