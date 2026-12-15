import VerifiedTalmud.Catalog
/-! 6:5:2. Test the scope of the demonstrative clause for direct use. Leave other vow formulas outside the test. Assume the object was specified. Either direct use or benefit falls within this prohibition. -/
namespace Talmud.TheDemonstrativeAndBenefitFromMeat
open Catalog

def words : List String := ["הלכה:", "הַנּוֹדֵר", "מִן", "הַבָּשָׂר", "כול׳.", "אָמַר", "רִבִּי", "הִילָא.", "מִכֵּיוָן", "שֶׁאָמַר.", "זֶה.", "אֲסָרוֹ", "עָלָיו", "הוּא", "וַהֲנָיָיתוֹ."]

abbrev withinClause (specified objectUse benefit : Bool) := specified && (objectUse || benefit)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ila-jerusalem» then decide ((words.drop 6).take 2 = ["רִבִּי", "הִילָא."]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-ila-jerusalem» = true ∧
     (words.drop 5).take 6 = ["אָמַר", "רִבִּי", "הִילָא.", "מִכֵּיוָן", "שֶׁאָמַר.", "זֶה."]) ∧
    (withinClause s true false = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (u b : Bool) :
    (inPassage «rabbi-ila-jerusalem» = true ∧
     (words.drop 11).take 4 = ["אֲסָרוֹ", "עָלָיו", "הוּא", "וַהֲנָיָיתוֹ."]) ∧
    (withinClause true u b = false ↔ u = false ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> cases b <;> decide

end Talmud.TheDemonstrativeAndBenefitFromMeat
