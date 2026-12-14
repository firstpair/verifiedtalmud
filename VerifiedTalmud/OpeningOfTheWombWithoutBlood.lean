import VerifiedTalmud.Catalog
/-! 21b:1–2. The first flag says it is certain blood came with it, the second that Rabbi Yehoshua’s view is followed. On the first view she is in doubt whether she gave birth or is a zava, so her bird offering is brought but not eaten. Rabbi Yehoshua holds the womb cannot open without blood, so she is certainly obligated (as one who gave birth or as a zava), and the offering is eaten whatever was seen. -/
namespace Talmud.OpeningOfTheWombWithoutBlood
open Catalog

def paragraph1 : List String := ["הרי", "זו", "ספק", "לידה", "ספק", "זיבה", "מביאה", "קרבן", "ואינו", "נאכל"]
def paragraph2 : List String := ["רבי", "יהושע", "אומר", "מביאה", "קרבן", "ונאכל", "שאי", "אפשר", "לפתיחת", "הקבר", "בלא", "דם"]

def words : List String := paragraph1 ++ paragraph2
abbrev offeringEaten (bloodCertain yehoshuaView : Bool) : Bool := bloodCertain || yehoshuaView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 10).take 3 = ["רבי", "יהושע", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 6).take 4 = ["מביאה", "קרבן", "ואינו", "נאכל"]) ∧
    (offeringEaten false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 16).take 6 = ["שאי", "אפשר", "לפתיחת", "הקבר", "בלא", "דם"]) ∧
    (offeringEaten b true = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.OpeningOfTheWombWithoutBlood
