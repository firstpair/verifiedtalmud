import VerifiedTalmud.Catalog
/-! 5:7:7. The first flag marks an animal, the second an impaired one. Rebbi Eleazar reads the list as describing the ox itself, so the owner of the pit is liable whether the ox is impaired or not. Rebbi Eleazar (רבי לעזר) of the Jerusalem Talmud is taken to be Rabbi Elazar ben Pedat. The flags are as before. For a son or daughter, a slave or slave-woman, he is exempt, impaired or not. -/
namespace Talmud.ImpairedOxFallsIntoThePit
open Catalog

def words : List String := ["נָפַל", "לְתוֹכוֹ", "שׁוֹר", "חֵרֵשׁ", "שׁוֹטֶה", "וְקָטָן", "חַיָיב.", "אָמַר", "רִבִּי", "לָעְזָר.", "כֵּינִי", "מַתְנִיתָא.", "שׁוֹר", "וְהוּא", "חֵרֵשׁ", "שׁוֹר", "וְהוּא", "שׁוֹטֶה", "[שׁוֹר", "וְהוּא", "קָטָן].", "בֵּן", "וּבַת", "עֶבֶד", "אוֹ", "אָמָה", "פָּטוּר."]

abbrev pitOwnerLiable (animal impaired : Bool) : Bool := animal

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 7).take 3 = ["אָמַר", "רִבִּי", "לָעְזָר."]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 12).take 6 = ["שׁוֹר", "וְהוּא", "חֵרֵשׁ", "שׁוֹר", "וְהוּא", "שׁוֹטֶה"]) ∧
    (pitOwnerLiable true i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (i : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 21).take 6 = ["בֵּן", "וּבַת", "עֶבֶד", "אוֹ", "אָמָה", "פָּטוּר."]) ∧
    (pitOwnerLiable false i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.ImpairedOxFallsIntoThePit
